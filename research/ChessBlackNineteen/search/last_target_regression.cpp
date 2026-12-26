#include "watch19.hpp"
using namespace Arrive;
int main(){init();Home b{};b.pc[R]=bit(2)|bit(4);b.pc[K]=bit(3);b.pc[P]=bit(10)|bit(12);b.o=b.pc[R]|b.pc[K]|b.pc[P];
 White z;z.quota=4;
 Watch::Outside known=Watch::Outside{}.add({35,N}); // d4
 assert(Watch::valid(z,known));assert(Watch::safe(b,z,known));
 int t=29; // f5
 U legacy=ext(3,b.o|z.o);
 assert(!(legacy&bit(t)));
 assert(rook(3,Watch::observed(b,z,known))&bit(35));
 assert(Watch::observed_entry(known.a[0],t,N,Watch::observed(b,z,known),b));
 auto w=z.add({t,N},true);
 assert(!Watch::lives(b,w,known.remove(0)));
 cout<<"Known blocker d4, legal Nf5 arrival, legacy last-target excludes f5, terminal lives false: PASS\n";
}
