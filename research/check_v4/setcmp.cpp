#include "pairs.hpp"
int main(){ map<int,set<array<int,8>>> S; for(int m:{1,5,11,15,7}){Types T;set<LP>P;enumtypes(T,P,m);for(auto&l:P){auto a=T.t[l.p],b=T.t[l.q];S[m].insert({a.mw,a.mb,a.c0,l.sp,b.mw,b.mb,b.c0,l.sq});} printf("mode %d: types %zu pairs %zu equal to mode 1: %d\n",m,T.t.size(),S[m].size(),(int)(S[m]==S[1]));fflush(stdout);} }
