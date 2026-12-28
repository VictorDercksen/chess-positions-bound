#pragma once
#include "pairs.hpp"
struct EE{u16 mx,mn,N;};
struct Fam{ Conts C; int nc; vector<u32> Sv; map<u32,int> Sid; vector<u32> Kv; map<u32,int> Kid; vector<int16_t> sub_,add_; // sub[c][S]->K, add[K][S]->c
  Types T; set<LP> Pset; vector<LP> P; vector<EE> tb; map<pair<int,int>,int> key; vector<int> ty_key,ty_fl,ty_v; vector<int> pC[4],pS[4]; vector<char> hasmain; // [key][c]
  vector<vector<char>> okS; // legal strip multisets [type*2+sd][S]
  static u32 ren(u32 v,int g){ Cont a=upk(v),b; for(int t=0;t<8;t++){int u=t; if(g&1)u^=4; if(g&2){if((u&3)==1)u+=1;else if((u&3)==2)u-=1;} b.n[u]=a.n[t];} return pk(b);}
  int sub(int c,int s){return sub_[c*165+s];} int add(int k,int s){return add_[k*165+s];}
  EE&e(int ty,int sd,int c,int s){ int v=ty_v[ty]; return tb[((size_t)(ty_key[ty]*2+(sd^ty_fl[ty]))*nc+pC[v][c])*165+pS[v][s]]; }
  bool hm(int ty,int c){return hasmain[ty_key[ty]*nc+pC[ty_v[ty]][c]];}
  int cellcol(int ty,int cell){return (cell/3+cell%3+T.t[ty].c0)&1;}
  bool fits(int ty,int cell,int t){ int k=t&3; if(k==1)return cellcol(ty,cell)==0; if(k==2)return cellcol(ty,cell)==1; if(k==3)return !((t<4?T.t[ty].mw:T.t[ty].mb)>>cell&1); return true;}
  Fam(int mode){ nc=C.v.size(); function<void(vector<u32>&,int)> gen=[&](vector<u32>&out,int mx){ function<void(int,int,u32)> r=[&](int t,int left,u32 v){if(t==8){out.push_back(v);return;}for(int k=0;k<=left;k++)r(t+1,left-k,v+((u32)k<<(4*t)));}; r(0,mx,0);}; gen(Sv,3);gen(Kv,6); for(size_t i=0;i<Sv.size();i++)Sid[Sv[i]]=i; for(size_t i=0;i<Kv.size();i++)Kid[Kv[i]]=i; if(Sv.size()!=165||Kv.size()!=3003){puts("size");exit(1);}
    sub_.assign(nc*165,-1);add_.assign(3003*165,-1); for(int c=0;c<nc;c++)for(int s=0;s<165;s++)if(subq(Sv[s],C.v[c]))sub_[c*165+s]=Kid[C.v[c]-Sv[s]]; for(int k=0;k<3003;k++)for(int s=0;s<165;s++)if(sz(Kv[k])+sz(Sv[s])<=6){auto it=C.id.find(Kv[k]+Sv[s]);if(it!=C.id.end())add_[k*165+s]=it->second;}
    enumtypes(T,Pset,mode); P.assign(Pset.begin(),Pset.end());
    for(int g=0;g<4;g++){pC[g].resize(nc);pS[g].resize(165);for(int c=0;c<nc;c++)pC[g][c]=C.id.at(ren(C.v[c],g));for(int s=0;s<165;s++)pS[g][s]=Sid.at(ren(Sv[s],g));}
    int nt=T.t.size(); for(int i=0;i<nt;i++){ auto w=T.t[i]; array<int,3> best={9999,9999,0}; for(int g=0;g<8;g++){auto f=[&](int m){int r=0;for(int j=0;j<12;j++)if(m>>j&1){int l=j/3,s=j%3;if(g&1)l=3-l;if(g&2)s=2-s;r|=1<<(3*l+s);}return r;};int a=f(w.mw),b=f(w.mb);if(g&4)swap(a,b);best=min(best,array<int,3>{a,b,g});} int g=best[2]; int c0=w.c0^(g&1); auto kk=make_pair(best[0],best[1]); if(!key.count(kk)){int z=key.size();key[kk]=z;} ty_key.push_back(key[kk]);ty_fl.push_back(g&1);ty_v.push_back((g&4?1:0)|(c0?2:0)); }
    int nk=key.size(); tb.assign((size_t)nk*2*nc*165,EE{0,0,0}); hasmain.assign(nk*nc,0);
    for(auto&kv:key){ char fn[99];sprintf(fn,"t/S_%d_%d.bin",kv.first.first,kv.first.second);FILE*f=fopen(fn,"rb");if(!f){printf("missing %s\n",fn);exit(1);} int k=kv.second; for(int c=0;c<nc;c++)for(int sd=0;sd<2;sd++){u32 n;if(fread(&n,4,1,f)!=1)exit(1);for(u32 i=0;i<n;i++){u32 a[4];if(fread(a,4,4,f)!=4)exit(1);if(a[3]>65535)exit(1);tb[((size_t)(k*2+sd)*nc+c)*165+Sid.at(a[0])]={(u16)a[1],(u16)a[2],(u16)a[3]};if(a[1])hasmain[k*nc+c]=1;}} fclose(f);}
    okS.assign(nt*2,vector<char>(165,0)); for(int i=0;i<nt;i++)for(int sd=0;sd<2;sd++)for(int code=0;code<729;code++){int x=code;u32 S=0;bool ok=true;for(int j=0;j<3;j++){int v=x%9;x/=9;if(v){if(!fits(i,(sd?9:0)+j,v-1))ok=false;S+=1u<<(4*(v-1));}} if(ok)okS[i*2+sd][Sid[S]]=1;}
    printf("types %d keys %d pairs %zu contents %d\n",nt,nk,P.size(),nc);fflush(stdout); }
  static bool H1(u32 v){ Cont c=upk(v); return c.n[wD]<4&&c.n[wL]<4&&c.n[bD]<4&&c.n[bL]<4&&c.n[wD]+c.n[bD]<=4&&c.n[wL]+c.n[bL]<=4; }
};
