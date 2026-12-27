#include "l3.hpp"
using namespace L3;
int main(){initg();L3::init();load("../lower/classV1.txt");for(int id:{69,88,122}){auto&c=CF[id];printf("conf %d A0 %d\n",id,c.A0);for(int r=7;r>=0;r--){for(int f=0;f<8;f++){int s=r*8+f;putchar(s==c.a?'A':s==c.b?'B':c.C0>>s&1?'#':'.');}puts("");}
 for(int q=0;q<=4;q++){vector<int> cand;for(size_t i=0;i<WN.size();i++)if(PC(WN[i].m&~c.C0)<=q)cand.push_back(i);printf(" q%d cands %zu:",q,cand.size());for(int i:cand){int lo=__builtin_ctzll(WN[i].m),hi=63-__builtin_clzll(WN[i].m);printf(" %c%d%c%d(%d)",'a'+lo%8,lo/8+1,'a'+hi%8,hi/8+1,PC(WN[i].m&~c.C0));}puts("");
  Sys T;if(!fix(c.C0,{4,4,c.A0},cand,T)){puts("  fix fails");continue;}u64 b=component(T);printf("  kept %zu cover %d of %d; missing",T.ws.size(),PC(b),PC(c.C0));for(int s=0;s<64;s++)if((c.C0&~b)>>s&1)printf(" %c%d",'a'+s%8,s/8+1);puts("");}
 for(u64 w:c.W){int lo=__builtin_ctzll(w),hi=63-__builtin_clzll(w);printf(" start window %c%d%c%d\n",'a'+lo%8,lo/8+1,'a'+hi%8,hi/8+1);}}}
