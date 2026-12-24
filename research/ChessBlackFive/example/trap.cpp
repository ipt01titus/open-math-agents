// Run beside the local coverage checker. The Python replay verifies that
// the repaired position has this exact black half and no white invaders.
#include "../search/fast.hpp"

int main() {
    init();
    core = 0xffffffff;
    // Internal rank 1 is Black's back rank. Lowercase FEN symbols
    // denote the defending black army, including the pawn now on b6.
    const string ranks[] = {"r...kb.r", "pp.qpppp", ".pnpbn..", "........"};
    Home repaired{};
    for (int r = 0; r < 4; ++r) {
        for (int f = 0; f < 8; ++f) {
            char piece = ranks[r][f];
            if (piece == '.') continue;
            auto kind = string("pnbrqk").find(piece);
            if (kind == string::npos) return 1;
            repaired.pc[kind] |= bit(8*r+f);
            repaired.o |= bit(8*r+f);
        }
    }
    Home b(start);
    for (auto [i,j] : vector<pair<int,int>>{
             {1,18}, {11,19}, {2,20}, {3,11}, {6,21}, {0,2}, {2,0}}) {
        b = b.go(i,j);
    }
    if (!(b.from(17) & bit(10)) || !(b.go(10,17) == repaired)) return 1;
    if (!Coverage::hold(repaired,3)) return 1;
    cout << "After 8...cxb6 Black can withstand three more landings.\n";
}
