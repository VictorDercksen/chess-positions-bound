// alpha-beta engine for 5x5 chess; score from side to move
#pragma once
#include "mini.hpp"
static const int VAL[6]={100,250,300,450,900,0};
struct TTE{U k;int16_t s;int8_t d,f;Mv m;};
struct Eng{vector<TTE> tt;U mask,nodes=0;Eng(int lg=20):tt(1ull<<lg),mask((1ull<<lg)-1){}
 static int ev(const Pos&x){int s=0;for(int c=0;c<2;c++){int v=0;for(int k=0;k<5;k++)v+=VAL[k]*__builtin_popcount(x.p[c][k]);for(B32 b=x.p[c][P];b;b&=b-1){int r=__builtin_ctz(b)/5;v+=12*(c?3-r:r-1);}
   B32 occ=x.o[0]|x.o[1];for(B32 b=x.p[c][N];b;b&=b-1)v+=4*__builtin_popcount(NA[__builtin_ctz(b)]&~x.o[c]);for(B32 b=x.p[c][B]|x.p[c][Q];b;b&=b-1)v+=3*__builtin_popcount(slide(__builtin_ctz(b),occ,4,8)&~x.o[c]);for(B32 b=x.p[c][R]|x.p[c][Q];b;b&=b-1)v+=3*__builtin_popcount(slide(__builtin_ctz(b),occ,0,4)&~x.o[c]);s+=c==x.t?v:-v;}return s;}
 static int cap(const Pos&x,Mv m){int o=x.t^1;for(int k=0;k<6;k++)if(x.p[o][k]>>m.d&1)return k+1;return 0;}
 static int ord(const Pos&x,Mv m){int c=cap(x,m);return (c?1000+VAL[c-1]*2-VAL[m.k]/8:0)+(m.pr?VAL[m.pr]:0);}
 int qs(const Pos&x,int a,int b){nodes++;int e=ev(x);if(e>=b)return e;if(e>a)a=e;Mv l[200];int n=gen(x,l),sc[200],m=0;for(int i=0;i<n;i++){if(cap(x,l[i])||l[i].pr==Q){sc[m]=ord(x,l[i]);l[m++]=l[i];}}
  for(int i=0;i<m;i++){int j=i;for(int k=i+1;k<m;k++)if(sc[k]>sc[j])j=k;swap(l[i],l[j]);swap(sc[i],sc[j]);Pos y=mk(x,l[i]);if(chk(y,x.t))continue;int s=-qs(y,-b,-a);if(s>e){e=s;if(s>a){a=s;if(s>=b)return s;}}}return e;}
 int go(const Pos&x,int d,int a,int b,int ply,U h){bool ic=chk(x,x.t);if(ic)d++;if(d<=0)return qs(x,a,b);nodes++;TTE&t=tt[h&mask];Mv hm{-1,0,0,0};if(t.k==h){hm=t.m;if(t.d>=d&&ply){int s=t.s;if(s>20000)s-=ply;else if(s<-20000)s+=ply;if(t.f==0||(t.f==1&&s>=b)||(t.f==2&&s<=a))return s;}}
  Mv l[200];int n=gen(x,l),sc[200],best=-32000,a0=a,lg=0;Mv bm=hm;for(int i=0;i<n;i++)sc[i]=(l[i].s==hm.s&&l[i].d==hm.d&&l[i].pr==hm.pr)?1<<20:ord(x,l[i]);
  for(int i=0;i<n;i++){int j=i;for(int k=i+1;k<n;k++)if(sc[k]>sc[j])j=k;swap(l[i],l[j]);swap(sc[i],sc[j]);Pos y=mk(x,l[i]);if(chk(y,x.t))continue;lg++;U hh=hsh(y);int s;if(lg==1)s=-go(y,d-1,-b,-a,ply+1,hh);else{int r=(lg>4&&d>=3&&sc[i]<1000&&!ic)?1:0;s=-go(y,d-1-r,-a-1,-a,ply+1,hh);if(s>a&&(r||s<b))s=-go(y,d-1,-b,-a,ply+1,hh);}
   if(s>best){best=s;bm=l[i];if(s>a){a=s;if(s>=b)break;}}}
  if(!lg)return ic?-30000+ply:0;int st=best;if(st>20000)st+=ply;else if(st<-20000)st-=ply;TTE&u=tt[h&mask];u={h,(int16_t)st,(int8_t)d,(int8_t)(best>=b?1:best<=a0?2:0),bm};return best;}
};
