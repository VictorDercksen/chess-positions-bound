#include "lm.h"
// LEVEL 0 Inv; 1 |checkers|<=2; 2 = 1 and every double check has a geometric un-move (no material); 3 any position needs un-move (no material);
// 4 un-move with BoardInv; 5,6 the same to depth 2,3. 9: <=1 checker (known false, for size only)
int main(int c,char**v){int L=atoi(v[1]);string b,t,cr,e;while(cin>>b>>t>>cr>>e){Pos p=parse(b,t,cr,e);bool ok=inv(p);
 int o[16],n=ok?checkers(p.b,findk(p.b,p.wtm),!p.wtm,o):0;
 if(ok&&L>=1)ok=n<=2; if(L==9)ok=ok&&n<=1;
 else if(ok&&(L>=3||(L==2&&n==2))){Opt x;x.material=L>=4;ok=hasPred(p,x,L<=4?1:L-3);}
 puts(ok?"1":"0");}}
