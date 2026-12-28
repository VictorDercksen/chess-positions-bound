#include "pairs.hpp"
int main(){ Types T7,T1;set<LP>P7,P1;enumtypes(T7,P7,7);enumtypes(T1,P1,5); set<array<int,8>> S; for(auto&l:P1){auto a=T1.t[l.p],b=T1.t[l.q];S.insert({a.mw,a.mb,a.c0,l.sp,b.mw,b.mb,b.c0,l.sq});}
 // argument list p q from stdin
 int p,q; while(scanf("%d %d",&p,&q)==2)for(auto&l:P7)if(l.p==p&&l.q==q){auto a=T7.t[p],b=T7.t[q];printf("p%d(%d/%d/%d) side%d q%d(%d/%d/%d) side%d  in the author's set: %s\n",p,a.mw,a.mb,a.c0,l.sp,q,b.mw,b.mb,b.c0,l.sq,S.count({a.mw,a.mb,a.c0,l.sp,b.mw,b.mb,b.c0,l.sq})?"YES":"no");} }
