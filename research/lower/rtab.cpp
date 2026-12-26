#include "rl.hpp"
int main(){load("gc6b.txt");for(int W=3;W<=8;W++)for(int H=max(W,4);H<=8;H++){u64 R=0;for(int y=0;y<H;y++)for(int x=0;x<W;x++)R|=1ull<<(y*8+x);RLres r=RL(R,20,false);printf("%d %d %d %d\n",W,H,pc(r.R),r.amax);fflush(stdout);}}
