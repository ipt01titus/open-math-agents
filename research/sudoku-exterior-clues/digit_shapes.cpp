#include "../sudoku-dense-cycles/MaskShapes.hpp"
// The capacity is a bound on the number of clues that can use this digit
// as their incoming digit across the separate erasure witnesses.
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    std::ofstream out(argv[1]);
    auto groups = make_shapes();
    for (auto &group : groups)
        for (auto &shape : group) {
            out << shape.holes << ' ' << shape.clues << ' ' << shape.capacity;
            for (Mask set : {7u, 63u, 73u, 219u, 27u, 11u, 15u, 511u})
                out << ' ' << int(shape.balance[set]);
            out << '\n';
        }
}
