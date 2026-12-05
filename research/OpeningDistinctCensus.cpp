// Exact clock and representative counts at five or six plies. Pass an empty temporary
// directory for the 32 sort partitions. Uses Disservin/chess-library 0.9.12.
#include "chess.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using namespace chess;
namespace fs = std::filesystem;
constexpr size_t Shards = 32;

struct Parent {
    PackedBoard pieces;
    std::uint64_t zobrist;
    unsigned clock;
    bool operator==(const Parent& x) const { return clock == x.clock && pieces == x.pieces; }
};
struct Hash {
    size_t operator()(const Parent& p) const { return p.zobrist ^ (p.clock * 0x9e3779b97f4a7c15ULL); }
};
struct Record {
    PackedBoard pieces;
    std::uint8_t clock, ordinary;
};
static_assert(sizeof(Record) == 26);

struct Enumerate {
    const unsigned depth;
    std::array<PackedBoard,6> past;
    std::unordered_map<Parent,bool,Hash> seen;
    std::array<std::ofstream, Shards> files;
    size_t parentsVisited = 0, emitted = 0;

    void walk(Board& b, unsigned ply) {
        const auto key = Board::Compact::encode(b);
        if (ply + 1 == depth) {
            ++parentsVisited;
            // "ordinary" refers to the child after a quiet move. The list includes
            // the parent and stops at the last pawn move or capture.
            const auto first = ply - b.halfMoveClock();
            bool ordinary = true;
            past[ply] = key;
            for (auto i = first; i <= ply; ++i)
                for (auto j = first; j < i; ++j) ordinary &= past[i] != past[j];
            auto [it, fresh] = seen.try_emplace(Parent{key,b.hash(),b.halfMoveClock()},ordinary);
            if (!fresh) {
                if (it->second || !ordinary) return;
                it->second = true;
            }
            Movelist children;
            movegen::legalmoves(children,b);
            for (auto m : children) {
                b.makeMove<true>(m);
                Record record{Board::Compact::encode(b),std::uint8_t(b.halfMoveClock()),
                              std::uint8_t(ordinary || b.halfMoveClock() == 0)};
                files[b.hash() % Shards].write(reinterpret_cast<const char*>(&record),sizeof(record));
                ++emitted;
                b.unmakeMove(m);
            }
            return;
        }
        past[ply] = key;
        Movelist moves;
        movegen::legalmoves(moves,b);
        for (auto m : moves) {
            b.makeMove<true>(m);
            walk(b,ply+1);
            b.unmakeMove(m);
        }
    }
};

struct Totals {
    size_t boards = 0, clocks = 0, ordinary = 0, noOrdinaryAtMinimum = 0;
    void read(const fs::path& path) {
        auto bytes = fs::file_size(path);
        if (bytes % sizeof(Record)) throw std::runtime_error("invalid record size");
        std::vector<Record> rows(bytes/sizeof(Record));
        std::ifstream input(path,std::ios::binary);
        if (!input.read(reinterpret_cast<char*>(rows.data()),bytes)) throw std::runtime_error("read failed");
        std::sort(rows.begin(),rows.end(),[](const auto& a, const auto& b) {
            return a.pieces == b.pieces ? a.clock < b.clock : a.pieces < b.pieces;
        });
        for (size_t i = 0; i < rows.size();) {
            ++boards;
            const size_t first = i;
            do {
                const auto k = rows[i].clock;
                bool clean = false;
                do { clean |= bool(rows[i++].ordinary); }
                while (i < rows.size() && rows[i].pieces == rows[first].pieces && rows[i].clock == k);
                ++clocks;
                ordinary += clean;
                if (k == rows[first].clock && !clean) ++noOrdinaryAtMinimum;
            } while (i < rows.size() && rows[i].pieces == rows[first].pieces);
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const auto depth = unsigned(std::stoul(argv[1]));
    if (depth != 5 && depth != 6) return 2;
    const fs::path dir(argv[2]);
    if (!fs::is_directory(dir) || !fs::is_empty(dir)) throw std::runtime_error("expected empty directory");
    const auto path = [&](size_t i) { return dir / (std::to_string(i) + ".bin"); };
    Enumerate census{depth};
    for (size_t i=0;i<Shards;++i) {
        census.files[i].exceptions(std::ios::failbit | std::ios::badbit);
        census.files[i].open(path(i),std::ios::binary);
    }
    Board b; census.walk(b,0);
    for (auto& f : census.files) f.close();
    Totals counts;
    for (size_t i=0;i<Shards;++i) counts.read(path(i));
    std::cout << "depth " << depth << "\nparent_paths " << census.parentsVisited
              << "\nparents_with_clock " << census.seen.size() << "\nchild_records " << census.emitted
              << "\nboards " << counts.boards << "\nboard_clock " << counts.clocks
              << "\nordinary " << counts.ordinary << "\nno_ordinary_at_minimum " << counts.noOrdinaryAtMinimum << "\n";
}
