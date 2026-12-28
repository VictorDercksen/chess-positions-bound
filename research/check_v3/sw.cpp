#include "steps.hpp"
int main(){init();for(auto n:vector<array<int,2>>{{4,31},{5,39}}){S s;node(n[0],n[1],10,0,s);puts(pic(s).c_str());FOR(z,KG[n[0]]&s.F){T t;t.s=s;t.a.clr();t.s.m[z][0]=8;t.s.tag[z]=0;capE[0]=0;capT[0]=2;bool g=exch(t,0,z,3);printf("%s: N for Q or R %d, men in use at most %d (nodes slots %d)\n",sq(z).c_str(),g,t.a.tot[0][0][0],pop(KG[n[0]]&s.F));}}}
