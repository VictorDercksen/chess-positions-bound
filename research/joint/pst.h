// Pawn states at file boundaries: (a,b,f,automaton state) merged by equivalence for the remaining files.
#pragma once
#include "kauto.hpp"
struct PS{ int CAP; bool useK; // CAP = cap of K1
 struct WG{int cls,p,b,f;}; vector<WG> wg; int wgOf[128]; int pcls[128];
 struct P{int a,b,f; int tm; int mm,dm,sm;}; // tm: final limit on m+d ; mm,dm,sm: largest m, d, m+d possible in any completion
 vector<vector<P>> st; vector<vector<vector<int>>> tr; // st[d], tr[d][s][wg] (-1 dead)
 vector<size_t> raw;
 // S: slack offset for small-board tests (40 standard); mx: max officers per side
 int lim(int a,int b,int f,int K)const{return min(KS-a-b-K,99);}
 bool val(int a,int b,int f,int m,int d,int T)const{int ea=max(m-7,0),eb=max(d-7,0);return m<=15&&d<=15&&a+ea<=8&&b+eb<=8&&2+2*a+2*b+m+d+ea+eb<=SL+f&&m+d<=T;}
 int KS=30,SL=40; // men limit for K (30 = 32 minus the kings), budget constant of Inv
 PS(int CAP_,bool useK_,int KS_=30,int SL_=40):CAP(CAP_),useK(useK_),KS(KS_),SL(SL_){ KAuto K(1,CAP,true);
  map<array<int,4>,int>g;for(int x=1;x<128;x++){string s=Local::toS(x);int p=0,b=0,f=0,u=0;for(char c:s)if(c=='W')p++,u++;else{b++;if(u)u--,f++;}array<int,4>k{useK?K.cls[x]:0,p,b,f};if(!g.count(k)){g[k]=wg.size();wg.push_back({k[0],p,b,f});}wgOf[x]=g[k];}
  typedef array<int,4> R; vector<vector<R>> rs(9); vector<vector<vector<int>>> rt(8); rs[0]={{0,0,0,0}}; // a,b,f,s
  for(int d=0;d<8;d++){map<R,int>id;rt[d].resize(rs[d].size());for(size_t i=0;i<rs[d].size();i++)for(auto&w:wg){R s=rs[d][i];int ns=useK?K.D[d][s[3]][w.cls]:0; if(useK)ns=K.D[d][s[3]][w.cls]; R u{s[0]+w.p,s[1]+w.b,s[2]+w.f,ns};if(u[0]>8||u[1]>8||!val(u[0],u[1],u[2]+0,0,0,99)){rt[d][i].push_back(-1);continue;}auto it=id.emplace(u,(int)rs[d+1].size());if(it.second)rs[d+1].push_back(u);rt[d][i].push_back(it.first->second);}}
  for(auto&x:rs)raw.push_back(x.size());
  st.resize(9);tr.resize(8);vector<int> mp(rs[8].size());
  {map<R,int>id;for(size_t i=0;i<rs[8].size();i++){R s=rs[8][i];int T=99;if(useK){int k=K.outv[s[3]];T=lim(s[0],s[1],s[2],k);}int best=0,mm=-1,dm=-1,sm=-1;for(int m=0;m<=15;m++)for(int d=0;d<=15;d++){if(val(s[0],s[1],s[2],m,d,99))best=max(best,m+d);if(val(s[0],s[1],s[2],m,d,T))mm=max(mm,m),dm=max(dm,d),sm=max(sm,m+d);}
    if(T>best)T=best; if(mm<0){mp[i]=-1;continue;} R k{s[0],s[1],s[2],T};auto it=id.emplace(k,(int)st[8].size());if(it.second)st[8].push_back({s[0],s[1],s[2],T,mm,dm,sm});mp[i]=it.first->second;}}
  for(int d=7;d>=0;d--){map<vector<int>,int>id;vector<int>mq(rs[d].size());for(size_t i=0;i<rs[d].size();i++){vector<int>k{rs[d][i][0],rs[d][i][1],rs[d][i][2]};int mm=-1,dm=-1,sm=-1;for(int t:rt[d][i]){int q=t<0?-1:mp[t];k.push_back(q);if(q>=0){auto&z=st[d+1][q];mm=max(mm,z.mm);dm=max(dm,z.dm);sm=max(sm,z.sm);}}
    if(mm<0){mq[i]=-1;continue;}auto it=id.emplace(k,(int)st[d].size());if(it.second){st[d].push_back({k[0],k[1],k[2],0,mm,dm,sm});tr[d].push_back(vector<int>(k.begin()+3,k.end()));}mq[i]=it.first->second;}mp=mq;}
 }
};
