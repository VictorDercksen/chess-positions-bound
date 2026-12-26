#include "rl.hpp"
int main(){load("gc6b.txt");auto show=[&](u64 R){clock_t t=clock();RLres r=RL(R,20,false);printf("squares %d -> core %d amax %d order %zu  %.2fs\n",pc(R),pc(r.R),r.amax,r.ord.size(),(clock()-t)/1e6);for(int y=7;y>=0;y--){for(int x=0;x<8;x++)putchar(!(R>>(y*8+x)&1)?'#':r.R>>(y*8+x)&1?'.':'o');puts("");}};
 int KX8[8]={1,2,-1,-2,1,2,-1,-2},KY8[8]={2,1,2,1,-2,-1,-2,-1};
 auto blob=[&](int s,bool z){u64 m=0;int x=s%8,y=s/8;for(int i=-1;i<2;i++)for(int j=-1;j<2;j++)if(!((x+i|y+j)&~7))m|=1ull<<((y+j)*8+x+i);if(z)for(int k=0;k<8;k++){int X=x+KX8[k],Y=y+KY8[k];if(!((X|Y)&~7))m|=1ull<<(Y*8+X);}return m;};
 int ps[][2]={{0,56},{0,63},{3,60},{24,39},{2,58},{4,56},{27,63},{27,60},{1,57},{18,45}};for(auto&p:ps)show(~(blob(p[0],1)|blob(p[1],1)));}
