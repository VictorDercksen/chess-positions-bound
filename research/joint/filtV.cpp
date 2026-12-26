// variants of the budget: arg CAP MODE. mode 0: Inv and K; 1: K without the budget of Inv (f dropped); 2: K with budget but f only through K... men+exc<=40+f replaced by exc<=16-pawns-K1 total
#include "kauto.hpp"
#include "board.hpp"
int main(int c,char**v){int C=atoi(v[1]),md=atoi(v[2]);KAuto K(1,C,true);string b,t,cr,e;Pos q;while(cin>>b>>t>>cr>>e){parse(b,t,q);bool s=!attacked(q.B,q.kx,q.ky,q.wtm)&&q.m[0]>=0&&q.m[1]>=0;int k=K.eval(q.word);bool ok=s&&k<=32-q.men;if(md==0)ok=ok&&invOK(q);puts(ok?"1":"0");}}
