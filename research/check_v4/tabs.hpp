#pragma once
#include "win.hpp"
struct Rank{ int rk[4096]; vector<int> subs[13]; int bin[13]; Rank(){for(int m=0;m<4096;m++){int p=__builtin_popcount(m);rk[m]=subs[p].size();subs[p].push_back(m);} for(int k=0;k<13;k++)bin[k]=subs[k].size();} };
// dense index: mixed radix over the types, digit = rank of the cell set among all sets of this size
struct Dense{ const Rank&R; int n[8]; u32 rad[8]; u64 size; int ts[8],nt=0; Dense(const Rank&R,const Cont&c):R(R){u64 r=1;for(int t=0;t<8;t++){n[t]=c.n[t];rad[t]=r;r*=R.bin[c.n[t]]; if(c.n[t])ts[nt++]=t;} size=r; if(r>=(1ull<<31)){fprintf(stderr,"big\n");exit(1);} }
  void dec(u32 ix,int*m)const{ for(int t=0;t<8;t++)m[t]=0; for(int k=0;k<nt;k++){int t=ts[k],b=R.bin[n[t]];m[t]=R.subs[n[t]][ix%b];ix/=b;} }
  u32 enc(const int*m)const{u32 r=0;for(int k=0;k<nt;k++){int t=ts[k];r+=(u32)R.rk[m[t]]*rad[t];}return r;} };
