#include "Mobility.hpp"
#include <unordered_map>
#include <sstream>
using U = std::uint64_t;
using Wide = unsigned __int128;
using Polynomial = std::array<unsigned, 7>;
struct ColumnTypes {
    std::array<unsigned char, 1 << 18> code{};
    std::vector<Polynomial> classes;
    ColumnTypes() {
        std::map<Polynomial, int> indices;
        std::array<U, 64> keep{}, rank{};
        for (int subset = 0; subset < 64; subset++) {
            rank[std::popcount(unsigned(subset))] |= U(1) << subset;
            for (int f = 0; f < 64; f++)
                if (!f || (subset & f) != f)
                    keep[f] |= U(1) << subset;
        }
        for (unsigned t = 0; t < code.size(); t++) {
            auto possible = keep[t & 63] & keep[(t >> 6) & 63] & keep[t >> 12];
            Polynomial counts{};
            for (int j = 0; j <= 6; j++)
                counts[j] = std::popcount(possible & rank[j]);
            auto [it, added] = indices.emplace(counts, indices.size());
            if (added)
                classes.push_back(counts);
            code[t] = it->second;
        }
        if (classes.size() != 84)
            throw std::logic_error("column polynomial catalogue");
    }
};
std::string decimal(Wide n) {
    std::string out;
    do {
        out += char('0' + n % 10);
    } while (n /= 10);
    std::reverse(out.begin(), out.end());
    return out;
}
struct Query {
    int pos, step, external;
};
void evaluate_boundary(const std::string &name, const Model &model, const Mobility &possible,
                       const ColumnTypes &cols, std::ostream &out) {
    std::array<int, 27> im, physical_column, physical_row;
    if (!model.alignment(parse(name), im))
        return;
    for (int i = 0; i < 27; i++) {
        physical_column[im[i]] = i % 9;
        physical_row[im[i]] = i / 9;
    }
    Local local(name);
    Bits bad(1u << 21);
    for (auto edge : local.edges) {
        unsigned diff = 0;
        for (int i = 0; i < 27; i++)
            if (edge >> i & 1)
                diff |= 1u << im[i];
        set(bad, ((1u << 27) - 1) ^ diff);
    }
    down(bad);
    std::array<std::array<Query, 8>, 27> query{};
    for (int x = 0; x < 27; x++) {
        int pos = im[x], i = 0;
        for (int y = 0; y < 27; y++)
            if (y != x && y % 9 / 3 == x % 9 / 3) {
                int d = (3 + (im[x] % 9) / 3 - (im[y] % 9) / 3) % 3;
                int external = y % 3 == x % 3 ? -1 : 2 * (y / 9) + y % 3 - (y % 3 > x % 3);
                query[pos][i++] = {im[y], d - 1, external};
            }
    }
    std::array<std::unordered_map<U, unsigned>, 28> frequencies;
    for (unsigned w = 0; w < bad.size(); w++) {
        U word = model.allowed[w] & ~bad[w];
        for (; word; word &= word - 1) {
            auto m = 64 * w + std::countr_zero(word);
            int rank = std::popcount(m);

            std::array<unsigned, 9> column{};
            for (auto left = m; left; left &= left - 1) {
                int pos = std::countr_zero(left);
                unsigned erased = m ^ (1u << pos), obstruction = 0;
                bool internal = false;
                for (auto q : query[pos]) {
                    if (m >> q.pos & 1)
                        continue;
                    if (q.step >= 0 && !(possible[q.pos][q.step][erased / 64] >> (erased % 64) & 1))
                        continue;
                    if (q.external < 0) {
                        internal = true;
                        break;
                    }
                    obstruction |= 1u << q.external;
                }
                if (internal)
                    continue;
                if (!obstruction)
                    throw std::logic_error("no incoming candidate");
                int c = physical_column[pos], row = physical_row[pos];
                column[c] |= obstruction << (6 * row);
            }
            std::array<unsigned char, 9> ids;
            for (int c = 0; c < 9; c++)
                ids[c] = cols.code[column[c]];
            std::sort(ids.begin(), ids.end());
            U key = 0;
            for (auto id : ids)
                key = (key << 7) | id;
            frequencies[rank][key]++;
        }
    }
    for (int rank = 0; rank <= 27; rank++) {
        std::array<Wide, 55> total{};
        unsigned population = 0;
        for (auto [key, count] : frequencies[rank]) {
            auto bits = key;
            std::array<U, 55> a{};
            a[0] = 1;
            for (int col = 0; col < 9; col++, bits >>= 7) {
                auto &p = cols.classes[bits & 127];
                for (int d = 6 * (col + 1); d >= 0; --d) {
                    U v = 0;
                    for (int e = 0; e <= std::min(d, 6); e++)
                        v += a[d - e] * p[e];
                    a[d] = v;
                }
            }
            population += count;
            for (int d = 0; d <= 54; d++)
                total[d] += Wide(count) * a[d];
        }
        if (total[0] != population)
            throw std::logic_error("empty exterior must pass");
        out << name << ' ' << rank << ' ' << population;
        for (auto v : total)
            out << ' ' << decimal(v);
        out << '\n' << std::flush;
    }
}
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    auto all = layouts();
    ColumnTypes cols;
    std::string name;
    int orbit;
    std::vector<std::string> names;
    while (in >> name >> orbit)
        names.push_back(name);
    std::vector<std::string> results(names.size());
    for (const std::string rep : {"123456789456789123789123456", "123456789457189236698237145"}) {
        Model model(parse(rep), all);
        auto moves = mobility(model.g, all);
#pragma omp parallel for schedule(dynamic)
        for (unsigned id = 0; id < names.size(); id++) {
            std::ostringstream stream;
            evaluate_boundary(names[id], model, moves, cols, stream);
            if (!stream.str().empty())
                results[id] = stream.str();
        }
    }
    for (auto &row : results) {
        if (row.empty())
            return 3;
        out << row;
    }
}
