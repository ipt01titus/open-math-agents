#pragma once
#include "Patterns.hpp"
struct Lookup {
    short id = -1;
    std::array<unsigned char, 3> stack;
    std::array<unsigned char, 9> digit;
};
void mark(const Band &b, const Catalogue &cat, int id, std::vector<Lookup> &names) {
    for (auto r : orders)
        for (auto s : orders)
            for (auto p : orders)
                for (auto q : orders)
                    for (auto z : orders) {
                        std::array<Three, 3> inside{p, q, z};
                        Band g;
                        Digits cols, rename, inverse;
                        for (int j = 0; j < 9; ++j) {
                            int k = 3 * s[j / 3] + inside[j / 3][j % 3];
                            cols[j] = k;
                            inverse[j] = b[9 * r[0] + k];
                            rename[inverse[j]] = j;
                        }
                        for (int i = 0; i < 27; ++i)
                            g[i] = rename[b[9 * r[i / 9] + cols[i % 9]]];
                        auto &slot = names[cat.rank(g)];
                        if (slot.id >= 0) {
                            if (slot.id != id)
                                throw std::logic_error("orbit overlap");
                            continue;
                        }
                        slot.id = id;
                        std::copy(s.begin(), s.end(), slot.stack.begin());
                        std::copy(inverse.begin(), inverse.end(), slot.digit.begin());
                    }
}
