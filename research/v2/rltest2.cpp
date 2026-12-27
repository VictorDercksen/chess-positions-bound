#include "rl.hpp"
static u64 nb(int s){u64 r=0;for(int dy=-1;dy<=1;dy++)for(int dx=-1;dx<=1;dx++){int x=s%8+dx,y=s/8+dy;if(x>=0&&y>=0&&x<8&&y<8)r|=1ull<<(y*8+x);}return r;}
int main(int c,char**v){load("gc6b.txt");for(int i=1;i+1<c;i+=2){int a=(v[i][1]-'1')*8+v[i][0]-'a',b=(v[i+1][1]-'1')*8+v[i+1][0]-'a';u64 R=~(nb(a)|nb(b));auto t=clock();RLres r=RL(R,24,false);printf("%s %s |R|=%d ok %d R=%d amax=%d windows %zu  %.1fs\n",v[i],v[i+1],pc(R),r.ok,pc(r.R),r.amax,r.fw.size(),(clock()-t)/1e6);fflush(stdout);}}
