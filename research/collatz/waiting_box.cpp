// Verify the first weighted crossing of every integer in [2, inclusive_limit].
// Build with g++ -O3 -std=c++17 waiting_box.cpp -o waiting_box -lgmpxx -lgmp.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>

using U = std::uint64_t;
using Wide = unsigned __int128;
struct Row { unsigned a, b; };
constexpr std::array<Row, 9> rows{{{1,1},{2,3},{1,3},{1,1},{4,9},{1,3},{1,1},{2,3},{2,9}}};

class Verification {
    std::vector<std::array<unsigned,9>> exponents;
    mpz_class next_power = 1;

    unsigned first_exponent(unsigned odd, unsigned row) {
        while (exponents.size() <= odd) {
            std::array<unsigned,9> entry;
            for (unsigned i = 0; i < rows.size(); ++i) {
                mpz_class quotient = rows[i].a * next_power / rows[i].b;
                entry[i] = quotient == 0 ? 0 : mpz_sizeinbase(quotient.get_mpz_t(), 2);
            }
            exponents.push_back(entry);
            next_power *= 3;
        }
        return exponents[odd][row];
    }

    static U narrow(Wide x) {
        if (x > std::numeric_limits<U>::max()) throw std::overflow_error("interval exceeds uint64");
        return static_cast<U>(x);
    }

    // start = n + u*i, current = y + v*i, 0 <= i <= last
    void visit(U n, U y, U u, U v, U last, unsigned p, unsigned e) {
        if (last == 0) u = v = 0;
        for (;;) {
            if (v % 2) {
                U next_u = narrow(2*Wide(u)), next_v = narrow(2*Wide(v));
                visit(n, y, next_u, next_v, last/2, p, e);
                visit(narrow(Wide(n)+u), narrow(Wide(y)+v), next_u, next_v, (last-1)/2, p, e);
                return;
            }
            unsigned row = y % 2 ? 0 : (y/2) % 9;
            if (e >= first_exponent(p, row)) {
                auto [a,b] = rows[row];
                U high_y = narrow(Wide(y)+Wide(v)*last);
                U high_n = narrow(Wide(n)+Wide(u)*last);
                if (Wide(a)*y >= Wide(b)*n || Wide(a)*high_y >= Wide(b)*high_n)
                    throw std::runtime_error("count crossing without endpoint witness");
                ++leaves;
                covered += last+1;
                if (p+e > longest || (p+e == longest && n < record)) {
                    longest = p+e;
                    record = n;
                }
                return;
            }
            if (y % 2) {
                y = narrow(3*Wide(y)+1);
                v = narrow(3*Wide(v));
                ++p;
            } else {
                y /= 2;
                v /= 2;
                ++e;
            }
        }
    }

public:
    U leaves = 0, covered = 0, record = 0;
    unsigned longest = 0;
    void run(U limit) {
        if (limit < 2) throw std::invalid_argument("inclusive limit must be at least 2");
        for (U n = 2; n <= std::min<U>(10, limit); ++n)
            visit(n, n, 9, 9, (limit-n)/9, 0, 0);
        if (covered != limit-1) throw std::runtime_error("incomplete coverage");
    }
};

int main(int argc, char **argv) {
    U limit = argc > 1 ? std::stoull(argv[1]) : (U(1)<<32);
    Verification result;
    result.run(limit);
    std::cout << "Limit " << limit << ", covered " << result.covered
              << ", leaves " << result.leaves << ", maximum time " << result.longest
              << ", least attaining start " << result.record << '\n';
}
