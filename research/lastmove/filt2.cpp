#include "dbl.h"
// args: D (max slider distance counted) geo(0 types,1 geometry,2 any double allowed)
int main(int c,char**v){int DD=atoi(v[1]),geo=atoi(v[2]);string b,t,cr,e;while(cin>>b>>t>>cr>>e){Pos p=parse(b,t,cr,e);bool ok=inv(p);
 if(ok){int o[16],k=findk(p.b,p.wtm);int n=checkers(p.b,k,!p.wtm,o),m=0;for(int i=0;i<n;i++){int j,d;ln(k,o[i],j,d);if(j<0||d<=DD)o[m++]=o[i];}
  ok=m<=1||(m==2&&(geo==2||dblOk(p.b,k,!p.wtm,o[0],o[1],geo)));}
 puts(ok?"1":"0");}}
