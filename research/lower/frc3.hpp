// FRC engine, version 3: windows with obstacles, families from gc output. a,b<=BC, total<=6
#pragma once
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;
static const int BC=3;static const u64 DARK=0xAA55AA55AA55AA55ull;static const u64 DK=DARK;
struct Win{int x0,y0,rot;u64 mask;int sq[12];int par;};static vector<Win> WN;
static vector<array<int,3>> TR;static int TI[6][6][8];// triples total<=6,a,b<=4
typedef unsigned __int128 u128;
static u128 fam[2][4096];static int gid[2][4096];static vector<u128> GF;static vector<int> GCAP;// family by colour parity and mask
static inline int pc(u64 x){return __builtin_popcountll(x);}
static inline unsigned wrefl(unsigned m,int h,int w){unsigned r=0;for(int s=0;s<12;s++)if(m>>s&1){int x=s%4,y=s/4;if(h)x=3-x;if(w)y=2-y;r|=1u<<(y*4+x);}return r;}
struct Nb{int j;u64 I;};static vector<Nb> NB[60];
static void loadG(const char*fn){memset(TI,-1,sizeof TI);for(int n=0;n<=6;n++)for(int a=0;a<=BC&&a<=n;a++)for(int b=0;b<=BC&&a+b<=n;b++){TI[a][b][n-a-b]=TR.size();TR.push_back({a,b,n-a-b});}
  memset(fam,0,sizeof fam);ifstream f(fn);string l;while(getline(f,l)){istringstream is(l);unsigned m,z;is>>m>>z;if(z)continue;u128 t=1,u=1;string s;while(is>>s){if(s[0]>51||s[1]>51)continue;int a=s[0]-'0',b=s[1]-'0',c=s[2]-'0';t|=(u128)1<<TI[a][b][c];u|=(u128)1<<TI[b][a][c];}
    for(int h=0;h<2;h++)for(int w=0;w<2;w++){unsigned r=wrefl(m,h,w);fam[0][r]=h?u:t;fam[1][r]=h?t:u;}}
  map<u128,int> id;for(int p=0;p<2;p++)for(int m=0;m<4096;m++){auto it=id.find(fam[p][m]);if(it==id.end()){id[fam[p][m]]=GF.size();gid[p][m]=GF.size();GF.push_back(fam[p][m]);}else gid[p][m]=it->second;}
  for(u128 g:GF){int cap=0;for(int n=1;n<=6;n++){bool ok=true;for(int a=0;a<=BC&&a<=n;a++)for(int b=0;b<=BC&&a+b<=n;b++)if(!(g>>TI[a][b][n-a-b]&1))ok=false;if(!ok)break;cap=n;}GCAP.push_back(cap);}
  for(int rot=0;rot<2;rot++){int W=rot?3:4,H=rot?4:3;for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){Win w;w.x0=x;w.y0=y;w.rot=rot;w.mask=0;w.par=(x+y)&1;for(int s=0;s<12;s++){int a=s%4,b=s/4;int X=x+(rot?b:a),Y=y+(rot?a:b);w.sq[s]=Y*8+X;w.mask|=1ull<<w.sq[s];}WN.push_back(w);}}
  // admissible neighbours: the difference sets are border strips of both windows
  for(int i=0;i<60;i++)for(int j=0;j<60;j++)if(i!=j){int in=pc(WN[i].mask&WN[j].mask);bool ok=false;if(WN[i].rot==WN[j].rot)ok=(in>=8&&abs(WN[i].x0-WN[j].x0)+abs(WN[i].y0-WN[j].y0)==1);else ok=in==9;if(ok)NB[i].push_back({j,WN[i].mask&WN[j].mask});}}
static inline unsigned relmask(const Win&w,u64 O){unsigned r=0;for(int s=0;s<12;s++)r|=(unsigned)(O>>w.sq[s]&1)<<s;return r;}
static bool linkOK(int gi,int gj,int dA,int lA,int dI,int lI,int dN,int lN,int rem){u128 g=GF[gi],h=GF[gj];
  for(size_t t=1;t<TR.size();t++)if(g>>t&1){int a=TR[t][0],b=TR[t][1],c=TR[t][2];
    if(a>dA+dI||b>lA+lI||a+b+c>dA+lA+dI+lI||a+b+c>rem)continue;
    for(int a2=0;a2<=dN&&a+a2<=BC;a2++)for(int b2=0;b2<=lN&&b+b2<=BC;b2++)for(int c2=0;a2+b2+c2<=dN+lN&&a+b+c+a2+b2+c2<=rem;c2++)
      for(int x=0;x<3;x++){if((x==0&&!a)||(x==1&&!b)||(x==2&&!c))continue;bool ok=false;
        for(int la=(x==0);la<=a&&!ok;la++)for(int lb=(x==1);lb<=b&&!ok;lb++)for(int lc=(x==2);lc<=c&&!ok;lc++){
          if(la+a2>BC||lb+b2>BC||la+a2+lb+b2+lc+c2>6)continue;if(!(h>>TI[la+a2][lb+b2][lc+c2]&1))continue;
          if(la>dI||lb>lI||la+lb+lc>dI+lI)continue;int ea=a-la,eb=b-lb,ec=c-lc;if(ea>dA||eb>lA||ea+eb+ec>dA+lA)continue;ok=true;}
        if(!ok)return false;}}
  return true;}
static unordered_map<u64,char> LM;
static inline bool linkC(int gi,int gj,int dA,int lA,int dI,int lI,int dN,int lN,int rem){if(rem>12)rem=12;u64 k=(u64)rem<<44|(u64)gi|(u64)gj<<10|(u64)dA<<20|(u64)lA<<23|(u64)dI<<26|(u64)lI<<30|(u64)dN<<34|(u64)lN<<37;auto it=LM.find(k);if(it!=LM.end())return it->second;bool r=linkOK(gi,gj,dA,lA,dI,lI,dN,lN,rem);LM[k]=r;return r;}
struct Clu{u64 w=0,core=0;int g[60];};
// the cluster (maximal set of mutually linked windows) that covers most squares
static void cluster(u64 O,Clu&best,int rem){u64 al=0;int*g=best.g;u64 fr=~O;for(int i=0;i<60;i++){if(pc(WN[i].mask&O)>4){g[i]=-1;continue;}unsigned m=relmask(WN[i],O);g[i]=gid[WN[i].par][m];if(GCAP[g[i]]>=1)al|=1ull<<i;else g[i]=-1;}
  u64 seen=0;best.w=best.core=0;
  while(al&~seen){int s=__builtin_ctzll(al&~seen);u64 c=1ull<<s,f=c;while(f){int i=__builtin_ctzll(f);f&=f-1;for(auto&n:NB[i]){int j=n.j;if((c>>j&1)||!(al>>j&1))continue;u64 I=n.I&fr,A=WN[i].mask&fr&~n.I,B=WN[j].mask&fr&~n.I;
        int dA=pc(A&DK),lA=pc(A&~DK),dB=pc(B&DK),lB=pc(B&~DK),dI=pc(I&DK),lI=pc(I&~DK);
        if(linkC(g[i],g[j],dA,lA,dI,lI,dB,lB,rem)&&linkC(g[j],g[i],dB,lB,dI,lI,dA,lA,rem)){c|=1ull<<j;f|=1ull<<j;}}}
    seen|=c;u64 cv=0,t=c;while(t){int i=__builtin_ctzll(t);t&=t-1;cv|=WN[i].mask&fr;}if(pc(cv)>pc(best.core)){best.core=cv;best.w=c;}}}
// pigeonhole: disjoint (outside O) windows with sum(cap+1)>n
static bool pig(const Clu&c,u64 O,int n,u64 used,u64 cand){if(n<0)return true;u64 t=cand;while(t){int i=__builtin_ctzll(t);t&=t-1;u64 r=0,u=t;u64 m=WN[i].mask&~O;while(u){int j=__builtin_ctzll(u);u&=u-1;if(!(WN[j].mask&m))r|=1ull<<j;}if(pig(c,O,n-GCAP[c.g[i]]-1,used|m,r))return true;if(n>=7*3&&0)break;}return false;}
struct Res{int code;u64 core,pocketLeft,parked;int np;};
static long long NCL=0;
static Res frc(u64 O,int n){Res r{0,0,0,0,0};Clu c;cluster(O,c,n);NCL++;r.core=c.core;if(!c.w||!pig(c,O,n,0,c.w)){r.code=1;return r;}
  u64 obst=~c.core;int need=n+4,k=0;Clu d;
  while(k<need){int rem=max(3,n-k),rem2=max(3,n-k-1);int pick=-1;
    int sc[64]={0};u64 q=c.w;while(q){int i=__builtin_ctzll(q);q&=q-1;for(int s:WN[i].sq)sc[s]++;}
    vector<pair<int,int>> cand;u64 fr=~obst;while(fr){int s=__builtin_ctzll(fr);fr&=fr-1;cand.push_back({sc[s],s});}sort(cand.begin(),cand.end());int tries=0;
    for(auto&cs:cand){if(++tries>40)break;u64 o2=obst|1ull<<cs.second;cluster(o2,d,rem2);NCL++;if((d.core|o2)!=~0ull)continue;if(!pig(d,o2,rem2,0,d.w))continue;pick=cs.second;break;}
    if(pick<0)break;obst|=1ull<<pick;r.parked|=1ull<<pick;c=d;k++;}
  r.np=k;if(k<need)r.code=3;
  u64 Q=~O&~r.core,ex=r.core&~r.parked;bool ch=true;
  while(Q&&ch){ch=false;for(int i=0;i<60&&Q;i++){u64 q=WN[i].mask&Q;if(!q||!(WN[i].mask&ex))continue;unsigned m=relmask(WN[i],~(ex|q));if(__builtin_popcount(m)>4)continue;u128 T=fam[WN[i].par][m];int d1=pc(q&DK),l1=pc(q&~DK);bool ok=d1<=BC&&l1<=BC&&d1+l1<=5;
     for(int a=0;ok&&a<=d1;a++)for(int b=0;ok&&b<=l1;b++)for(int e=0;ok&&a+b+e<=d1+l1;e++)if(!(T>>TI[a][b][e]&1))ok=false;
     u64 I=WN[i].mask&ex;if(pc(I&DK)<d1||pc(I&~DK)<l1||pc(I)<d1+l1)ok=false;if(ok){Q&=~q;ex|=q;ch=true;}}}
  r.pocketLeft=Q;if(Q&&!r.code)r.code=2;return r;}
