// Inv and K1(pawn columns) <= 32 - men, K1 = min captures in the lumped flow relaxation
#include "kauto.hpp"
#include "board.hpp"
int main(int argc,char**argv){int F=argc>1?atoi(argv[1]):1,C=argc>2?atoi(argv[2]):5;KAuto K(F,C,true);string b,t,c,e;Pos q;while(cin>>b>>t>>c>>e){parse(b,t,q);puts(invOK(q)&&K.eval(q.word)<=32-q.men?"1":"0");}}
