#include "dbl.h"
#include "dray.h"
// FINAL CONDITION: 0/1 checker, or 2 with okDouble. arg: DK (sliders further than DK ignored)
int main(int c,char**v){int DK=c>1?atoi(v[1]):7;string b,t,cr,e;while(cin>>b>>t>>cr>>e){Pos p=parse(b,t,cr,e);bool ok=inv(p);
 if(ok){bool M=!p.wtm;int o[16],k=findk(p.b,p.wtm);int n=checkers(p.b,k,M,o);vector<Item> I;for(int i=0;i<n;i++){int s=o[i];int dx=(s&7)-(k&7),dy=(s>>3)-(k>>3);if(!M)dy=-dy;char L=toupper(p.b[s]);
   if(L=='P')I.push_back({2,dx,dy,false,L});else if(L=='N')I.push_back({1,dx,dy,false,L});else{int d=max(abs(dx),abs(dy));if(d<=DK)I.push_back({0,dx/d,dy/d,d>=2,L});}}
  int f=k&7,r=M?k>>3:7-(k>>3);ok=I.size()<=1||(I.size()==2&&okDouble(f,r,I[0],I[1]));}
 puts(ok?"1":"0");}}
