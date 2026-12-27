// last step: kings a1, a8, own men around them -> a member of V0
#include "ops.hpp"
int main(){ini();St S;bool ok=encOwn(0,56,S);printf("enclosed with own men %d, locked squares %d, men in region at most %d, |R| %d\n%s",ok,pc(S.U),maxmen(S),pc(S.R),show(S).c_str());
 bool a=exchange(S,0,8,0b1011,0b0011,0),b=exchange(S,1,48,0b1011,0b0011,0);printf("queen or rook on a2: %d, on a7: %d\n",a,b);XF=1ull<<16|1ull<<40;bool r=regrowX(S);absorbU(S);u64 w=0;for(int y=0;y<4;y++)for(int x=5;x<8;x++)w|=1ull<<(y*8+x);bool in=false;for(int q:S.w)in|=WM[q]==w;
 printf("a3, a6 emptied %d, region %d, safe %d, |R| %d, men %d, window f1-h4 in the region %d, unknown squares left %d\n%s",!(S.U&XF)&&!(S.R&XF),r,safe(S),pc(S.R),maxmen(S),in,pc(S.U),show(S).c_str());}
