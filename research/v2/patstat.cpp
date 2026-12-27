#include "pat.hpp"
int main(){mt19937 g(1);// capacity against number of usable / pass / blocked cells
 for(int bl=0;bl<=5;bl++)for(int ps=0;ps<=4;ps++){map<int,int>H;for(int it=0;it<40;it++){int a[12];iota(a,a+12,0);shuffle(a,a+12,g);Pat p={0,0,0,0,0};for(int i=0;i<12;i++)if(i>=bl){if(i<bl+ps)p.P|=1u<<a[i];else p.U|=1u<<a[i];}Cap c=capOf(p);int z=__builtin_popcount(c.zb);H[c.k*10+min(z,2)]++;}
  printf("blocked %d pass %d:",bl,ps);for(auto&h:H)printf(" k%d/z%d:%d",h.first/10,h.first%10,h.second);puts("");fflush(stdout);}}
