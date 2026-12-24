// Count leaves in an unfolded, deliberately relaxed White strategy tree.
// Compile via verify.sh. The Board and M definitions come from ChessReset118/census/split.cpp.
#include "rules.hpp"

using Cost = uint32_t;
struct Record {
    Board board;
    Cost value;
    int depth;
    bool lowerOnly;
};
vector<Record> cache;

// Hashes choose eviction slots only. Check full equality on every hit.
// Only White-to-move nodes are stored.
bool same(const Board& a, const Board& b) {
    return a.side[0] == b.side[0] && a.side[1] == b.side[1]
        && a.ep == b.ep && a.rights == b.rights && equal(a.pc, a.pc + 6, b.pc);
}
size_t slot(const Board& p) {
    BB u = 24501 + p.ep + p.rights * 128;
    for (BB b : p.side) u = (u ^ b) * 0x9e3779b97f4a7c15ull;
    for (BB b : p.pc) u = (u ^ b) * 0x9e3779b97f4a7c15ull;
    return (u ^ (u >> 32)) & (cache.size() - 1);
}

// Ordering affects time only. Visit captures and central pawn moves early.
int priority(const Board& p, M m) {
    if (p.side[0] & bit(m.b)) return -10;
    if (m.t == P && m.a - m.b == 8)
        return int(string("edcghabf").find('a' + m.b % 8));
    return m.t == N ? 4 : m.t == P ? 9 : 10;
}

// Return min(cap, true value) for 1 <= depth <= 5, cap >= 1.
Cost white(const Board&, int, Cost);
Cost black(const Board& p, int depth, Cost cap) {
    if (cap == 1) return 1;
    Cost n = 0;
    if (depth == 1) {
        p.each<0>(1, [&](M m) {
            if (p.moved(1, m).checked(1)) return false;
            return ++n == cap;
        });
        return max(Cost(1), n);
    }

    // All legal Black replies are separate branches, even at transpositions.
    // No legal reply, including a mate in one, means one terminal leaf.
    pair<int, M> replies[512];
    p.each<0>(1, [&](M m) {
        if (p.moved(1, m).checked(1)) return false;
        assert(n < size(replies));
        replies[n++] = {priority(p, m), m};
        return n == cap;
    });
    if (n == 0 || n == cap) return max(Cost(1), n);

    // Every reply contributes at least one leaf. Replace its provisional
    // contribution of one by its clipped cost, saturating at cap.
    Cost total = n;
    for (Cost i = 0; i < n; ++i) {
        Cost j = i;
        for (Cost k = i + 1; k < n; ++k)
            if (replies[k].first < replies[j].first) j = k;
        swap(replies[i], replies[j]);
        const auto q = p.moved(1, replies[i].second);
        total += white(q, depth - 1, cap - total + 1) - 1;
        if (total == cap) return cap;
    }
    return total;
}

Cost white(const Board& p, int depth, Cost cap) {
    if (cap == 1) return 1;
    auto& r = cache[slot(p)];
    if (r.depth == depth && (!r.lowerOnly || r.value >= cap) && same(r.board, p))
        return min(r.value, cap);

    Cost best = cap;
    bool any = false;
    pair<int, M> others[512];
    size_t n = 0;
    p.each<0>(0, [&](M m) {
        auto q = p.moved(0, m);
        if (q.checked(0)) return false;
        any = true;
        if (q.checked(1)) {
            best = black(q, depth, best);
        } else {
            assert(n < size(others));
            others[n++] = {(p.side[1] & bit(m.b)) ? 0 : m.t == Q ? 1 : 2, m};
        }
        return best == 1;
    });
    if (!any) best = 1;
    for (int k = 0; k <= 2 && best > 1; ++k) {
        for (size_t i = 0; i < n && best > 1; ++i)
            if (others[i].first == k)
                best = black(p.moved(0, others[i].second), depth, best);
    }

    if (depth >= r.depth - 1) r = {p, best, depth, best == cap};
    return best;
}

// If the four-turn bound is exact and below the cap, first reserve
// that many leaves, apportioned among Black's first replies. Extending
// each reply by another pair of plies can only raise its contribution.
Cost extend(const Board& root, Cost base, Cost cap) {
    vector<pair<int, M>> moves;
    root.each<0>(1, [&](M m) {
        if (!root.moved(1, m).checked(1)) moves.push_back({priority(root, m), m});
        return false;
    });
    assert(moves.size() == 20);
    stable_sort(moves.begin(), moves.end(),
                [](auto a, auto b) { return a.first < b.first; });
    Cost total = base;
    for (const auto& entry : moves) {
        const auto child = root.moved(1, entry.second);
        const Cost previous = white(child, 3, cap);
        assert(previous <= total);
        total -= previous;
        total += white(child, 4, cap - total);
        if (total == cap) break;
    }
    return total;
}

int main(int argc, char** argv) {
    init();
    map<string, Board> roots;
    start.each<0>(0, [&](M m) {
        auto q = start.moved(0, m);
        if (!q.checked(0)) {
            auto result = roots.emplace(m.uci(), q);
            assert(result.second);
        }
        return false;
    });
    assert(roots.size() == 20);
    if (argc == 1) {
        for (const auto& r : roots) cout << r.first << '\n';
        return 0;
    }
    if (argc != 2 || !roots.count(argv[1])) return 2;
    cache.resize(1u << 21);
    constexpr Cost cap = 22711;
    const auto& root = roots.at(argv[1]);
    Cost v = 1;
    ostringstream line;
    line << argv[1];
    // The true number cannot decrease when we extend the horizon.
    for (int d = 1; d <= 5; ++d) {
        if (v < cap) v = d == 5 ? extend(root, v, cap) : black(root, d, cap);
        line << " " << v;
    }
    cout << line.str() << endl;
    return v < 22710 ? 1 : 0;
}
