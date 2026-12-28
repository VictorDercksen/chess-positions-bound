#pragma once
// node tables: reading, transforms, reachability

#include "eng11.hpp"
static u64 mir(u64 m){u64 r=0;FOR(z,m)r|=bb(z^7);return r;}static u64 flp(u64 m){u64 r=0;FOR(z,m)r|=bb(z^56);return r;}
struct Key{u64 w,p;int a,b;bool operator<(const Key&o)const{return tie(w,p,a,b)<tie(o.w,o.p,o.a,o.b);}bool operator==(const Key&o)const{return w==o.w&&p==o.p&&a==o.a&&b==o.b;}};
struct KH{size_t operator()(const Key&k)const{u64 h=k.w*0x9E3779B97F4A7C15ull^(k.p*0xC2B2AE3D27D4EB4Full);h^=(u64)(k.a*64+k.b)*0x165667B19E3779F9ull;return h^h>>29;}};
// transform f: bit 0 left-right mirror, bit 1 exchange of colours with ranks turned
static Key trk(Key k,int f){if(f&1){k.w=mir(k.w);k.p=mir(k.p);k.a^=7;k.b^=7;}if(f&2){u64 w=flp(k.p),p=flp(k.w);k.w=w;k.p=p;int a=k.b^56,b=k.a^56;k.a=a;k.b=b;}return k;}
static int repf(u64 w,u64 p){int bf=0;array<u64,2> best={w,p};for(int f=1;f<4;f++){Key k=trk({w,p,0,1},f);array<u64,2> q={k.w,k.p};if(q<best)best=q,bf=f;}return bf;}
static Use tru(const Use&u,int f){Use r=u;for(int c=0;c<2;c++){int s=f&2?1-c:c;for(int i=0;i<9;i++){int d=i/3,l=i%3;bool sw=(f&1)^(f>>1&1);r.q[c][i]=u.q[s][sw?l*3+d:i];}r.n8[c]=u.n8[s];r.n3[c]=u.n3[s];for(int i=0;i<9;i++){int d=i/3,l=i%3;bool sw=(f&1)^(f>>1&1);int v=u.o[s][sw?l*3+d:i];r.o[c][i]=sw?(v%3)*3+v/3:v;}r.o8[c]=u.o8[s];r.o3[c]=u.o3[s];}return r;}
static bool homeP(u64 w,u64 p){return !(w&~0xFF00ull)&&!(p&~0x00FF000000000000ull);}
