## Additional first arrivals

The separate verifier `extra.cpp` uses the same headers as `rankproof.cpp`. If White's first entry is a capture on d6 or h7 in either rook phase, Black can recapture with ...cxd6 or ...Rxh7 respectively. The verifier applies the same four-entry test as after ...hxg6. Both endpoints of the a8–c8 rook shuttle pass.

When Black's rook stands on a8, a first Bh5 or Qh5 can be met by ...g6. The verifier treats h5 as an optional White queen square, which also includes a bishop. It then verifies both endpoints of a new rook shuttle between a8 and b8. This argument does not cover Bh5 or Qh5 against the rook on c8.

The small program `counts.cpp` enumerates 26 capture pairs and 58 noncapture pairs in each phase. Four types can capture on d6 and three on h7. Combining both verifiers gives 60 certified pairs of 84 in both phases, plus two further pairs when the rook is on a8. These are counts of geometric possibilities only.

```sh
g++ -std=c++20 -O3 -march=native extra.cpp -o extra
./extra
g++ -std=c++20 -O2 counts.cpp -o counts
./counts
```
