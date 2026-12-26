#include "kauto.hpp"
#include "board.hpp"
int main(int argc,char**argv){int F=atoi(argv[1]),CAP=atoi(argv[2]);bool lump=atoi(argv[3]);KAuto K(F,CAP,lump);printf("F=%d CAP=%d lump=%d edge %d classes %zu raw",F,CAP,lump,K.n,K.rep.size());for(auto&s:K.S)printf(" %zu",s.size());printf(" | min");for(int x:K.msize)printf(" %d",x);
 ifstream in("survInv.txt");double w,s=0;string l,b,t,c,e;int lr=0;while(in>>w>>l>>b>>t>>c>>e){Pos q;parse(b,t,q);int k=K.eval(q.word);bool rej=k>32-q.men;if(!rej)s+=w;else if(l=="L")lr++;}printf(" | score %.4e legalrej %d\n",s*8.7267131698862e45/500000,lr);}
