// rules, macrostates, move generators: copied unchanged from ../exact/macro3.cpp
// Exact reachability on small boards, macrostate by macrostate.
// usage: macro W H FEN promos(e.g. NBRQ) dbl(0/1) castle(0/1) name
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64; typedef uint8_t u8;
int W,H,S; u32 FULL,LIGHT,DARK; bool DBL,CAS; string PROMO;
enum{N,LB,DB,R,Q};
const char* TN[5]={"N","B","B","R","Q"};
u32 Natt[32],Katt[32],Patt[2][32]; // Patt[c][s]: squares attacked by pawn of c on s
u32 RM_[32],BM_[32]; vector<u32> RT[32],BT[32];
vector<vector<int>> rays[32];
u32 sl(int s,u32 occ,int a,int b){u32 r=0;for(int d=a;d<b;d++)for(int t:rays[s][d]){r|=1u<<t;if(occ>>t&1)break;}return r;}
inline u32 ratt(int s,u32 o){return RT[s][_pext_u32(o,RM_[s])];}
inline u32 batt(int s,u32 o){return BT[s][_pext_u32(o,BM_[s])];}
int KH[2]={-1,-1},RH[2]={-1,-1},KD[2],RD[2]; // castling squares; right per colour toward RH
vector<u32> UN[8]; u32 CB[33][9];
void init(){
  S=W*H; FULL=S==32?~0u:(1u<<S)-1;
  int dx[8]={1,-1,0,0,1,1,-1,-1},dy[8]={0,0,1,-1,1,-1,1,-1};
  for(int s=0;s<S;s++){int f=s%W,r=s/W; if((f+r)&1)LIGHT|=1u<<s; rays[s].resize(8);
    for(int d=0;d<8;d++){int x=f+dx[d],y=r+dy[d];while(x>=0&&x<W&&y>=0&&y<H){rays[s][d].push_back(y*W+x);x+=dx[d];y+=dy[d];}}
    for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++){int x=f+a,y=r+b;if(x<0||x>=W||y<0||y>=H||(!a&&!b))continue;
      if(abs(a)<=1&&abs(b)<=1)Katt[s]|=1u<<(y*W+x); if(abs(a*b)==2)Natt[s]|=1u<<(y*W+x);}
    for(int c=0;c<2;c++){int y=r+(c?-1:1);for(int a=-1;a<=1;a+=2){int x=f+a;if(x>=0&&x<W&&y>=0&&y<H)Patt[c][s]|=1u<<(y*W+x);}}
    RM_[s]=sl(s,0,0,4);BM_[s]=sl(s,0,4,8);
    RT[s].resize(1u<<__builtin_popcount(RM_[s]));for(u32 i=0;i<RT[s].size();i++)RT[s][i]=sl(s,_pdep_u32(i,RM_[s]),0,4);
    BT[s].resize(1u<<__builtin_popcount(BM_[s]));for(u32 i=0;i<BT[s].size();i++)BT[s][i]=sl(s,_pdep_u32(i,BM_[s]),4,8);
  }
  DARK=FULL&~LIGHT;
  for(int n=0;n<=32;n++)for(int k=0;k<9;k++)CB[n][k]=k==0?1:(n==0?0:CB[n-1][k-1]+CB[n-1][k]);
  for(int k=1;k<8;k++){ if(CB[S][k]>3000000)break; UN[k].reserve(CB[S][k]); u64 m=(1ull<<k)-1; while(m<(1ull<<S)){UN[k].push_back(m);u64 c=m&-m,r=m+c;m=(((r^m)>>2)/c)|r;}}
}
inline u32 crank(u32 m){u32 r=0;int i=1;while(m){int b=__builtin_ctz(m);m&=m-1;r+=CB[b][i++];}return r;}
struct Pos{u32 p[2],q[2][5],k[2];
  u32 occ(int c)const{return p[c]|q[c][0]|q[c][1]|q[c][2]|q[c][3]|q[c][4]|k[c];}};
inline bool attacked(const Pos&P,int by,int s,u32 occ){
  if(Patt[by^1][s]&P.p[by])return true; if(Natt[s]&P.q[by][N])return true; if(Katt[s]&P.k[by])return true;
  if(ratt(s,occ)&(P.q[by][R]|P.q[by][Q]))return true; if(batt(s,occ)&(P.q[by][LB]|P.q[by][DB]|P.q[by][Q]))return true; return false;}
struct Key{u32 wp,bp;u64 mat;u32 st; bool operator==(const Key&o)const{return wp==o.wp&&bp==o.bp&&mat==o.mat&&st==o.st;}
  bool operator<(const Key&o)const{return tie(wp,bp,mat,st)<tie(o.wp,o.bp,o.mat,o.st);}};
// st: bits0-1 rights, bits 2..: ep+1
struct KH_{size_t operator()(const Key&k)const{u64 h=k.wp*0x9E3779B97F4A7C15ull^k.bp*0xC2B2AE3D27D4EB4Full^k.mat*0x165667B19E3779F9ull^k.st*0x27D4EB2F165667C5ull;return h^h>>29;}};
struct Grp{int c,t,k;u32 cm;u32 cnt;};
struct Macro{Key key;int n[2][5];int ep;int rights;vector<Grp>g;u32 occ0;u64 size;u8*ent;bool hasReach=false;
  void build(){occ0=key.wp|key.bp;for(int c=0;c<2;c++)for(int t=0;t<5;t++)n[c][t]=key.mat>>(4*(5*c+t))&15;
    rights=key.st&3;ep=(int)(key.st>>2)-1; int nn[2][5];memcpy(nn,n,sizeof n);
    for(int c=0;c<2;c++)if(rights>>c&1){occ0|=1u<<KH[c]|1u<<RH[c];nn[c][R]--;}
    g.clear();u32 fr=FULL&~occ0;int fl=__builtin_popcount(fr&LIGHT),fd=__builtin_popcount(fr&DARK);size=1;
    for(int t=LB;t<=DB;t++)for(int c=0;c<2;c++)if(nn[c][t]){int&f=t==LB?fl:fd;u32 cn=CB[f][nn[c][t]];g.push_back({c,t,nn[c][t],t==LB?LIGHT:DARK,cn});f-=nn[c][t];size*=cn; if(f<0){size=0;return;}}
    int f=fl+fd;auto add=[&](int c,int t,int k){if(!k)return;u32 cn=CB[f][k];g.push_back({c,t,k,FULL,cn});f-=k;size*=cn;};
    for(int c=0;c<2;c++)if(!(rights>>c&1))add(c,5,1);
    add(0,N,nn[0][N]);add(1,N,nn[1][N]);add(0,R,nn[0][R]);add(1,R,nn[1][R]);add(0,Q,nn[0][Q]);add(1,Q,nn[1][Q]);
  }
  u64 rank(const Pos&P)const{u32 fr=FULL&~occ0;u64 r=0;for(const Grp&x:g){u32 A=fr&x.cm;u32 b=x.t==5?P.k[x.c]:P.q[x.c][x.t]&~occ0; r=r*x.cnt+(x.k==1?__builtin_popcount(A&(b-1)):crank(_pext_u32(b,A)));fr&=~b;}return r;}
  void unrank(u64 r,Pos&P)const{memset(&P,0,sizeof P);P.p[0]=key.wp;P.p[1]=key.bp;u32 d[12];for(int i=g.size()-1;i>=0;i--){d[i]=r%g[i].cnt;r/=g[i].cnt;}
    u32 fr=FULL&~occ0;for(size_t i=0;i<g.size();i++){const Grp&x=g[i];u32 b=_pdep_u32(x.k==1?1u<<d[i]:UN[x.k][d[i]],fr&x.cm);if(x.t==5)P.k[x.c]=b;else P.q[x.c][x.t]=b;fr&=~b;}
    for(int c=0;c<2;c++)if(rights>>c&1){P.k[c]=1u<<KH[c];P.q[c][R]|=1u<<RH[c];}}
};
inline u32 pawnTargets(int c,int s){return Patt[c][s];}
template<class F> inline void each(u32 b,F f){while(b){int s=__builtin_ctz(b);b&=b-1;f(s);}}
u32 patts(const Pos&P,int c,int t,int s,u32 occ){switch(t){case N:return Natt[s];case LB:case DB:return batt(s,occ);case R:return ratt(s,occ);case Q:return ratt(s,occ)|batt(s,occ);default:return Katt[s];}}
inline bool safe(const Pos&P,int c){return !attacked(P,c^1,__builtin_ctz(P.k[c]),P.occ(0)|P.occ(1));}
// reversible successors (same macrostate)
template<class F> void genRev(const Macro&M,const Pos&P,int t,F f){
  if(M.ep>=0)return; u32 occ=P.occ(0)|P.occ(1); u32 fixed=(M.rights>>t&1)?(1u<<KH[t]|1u<<RH[t]):0;
  Pos X=P;
  for(int ty=0;ty<6;ty++){u32&bb=ty==5?X.k[t]:X.q[t][ty];u32 orig=bb;
    each(orig&~fixed,[&](int s){each(patts(P,t,ty,s,occ)&~occ,[&](int d){bb=orig^(1u<<s)^(1u<<d);
       u32 o2=occ^(1u<<s)^(1u<<d); if(!attacked(X,t^1,__builtin_ctz(X.k[t]),o2))f(X);});});bb=orig;}
}
// reversible predecessors q=(Y,1-t) of p=(X,t), q valid
template<class F> void genPred(const Macro&M,const Pos&P,int t,F f){
  int m=t^1; u32 occ=P.occ(0)|P.occ(1); u32 fixed=(M.rights>>m&1)?(1u<<KH[m]|1u<<RH[m]):0; Pos X=P;
  for(int ty=0;ty<6;ty++){u32&bb=ty==5?X.k[m]:X.q[m][ty];u32 orig=bb;
    each(orig&~fixed,[&](int s){each(patts(P,m,ty,s,occ)&~occ,[&](int d){bb=orig^(1u<<s)^(1u<<d);
       u32 o2=occ^(1u<<s)^(1u<<d); if(!attacked(X,m,__builtin_ctz(X.k[t]),o2))f(X);});});bb=orig;}
}
// all moves leaving the macrostate
template<class F> void genIrr(const Macro&M,const Pos&P,int t,F f){
  int o=t^1; u32 me=P.occ(t),op=P.occ(o),occ=me|op; 
  auto emit=[&](Pos&X,int rights,int ep){ if(!safe(X,t))return; Key k; k.wp=X.p[0];k.bp=X.p[1];k.mat=0;
     for(int c=0;c<2;c++)for(int ty=0;ty<5;ty++)k.mat|=(u64)__builtin_popcount(X.q[c][ty])<<(4*(5*c+ty)); k.st=rights|(ep+1)<<2; f(X,k);};
  auto cap=[&](Pos&X,int d){u32 b=~(1u<<d);X.p[o]&=b;for(int i=0;i<5;i++)X.q[o][i]&=b;};
  auto rt=[&](int s,int d){int r=M.rights;for(int c=0;c<2;c++)if(r>>c&1)if(s==KH[c]||s==RH[c]||d==KH[c]||d==RH[c])r&=~(1<<c);return r;};
  for(int ty=0;ty<6;ty++){u32 bb=ty==5?P.k[t]:P.q[t][ty];
    each(bb,[&](int s){each(patts(P,t,ty,s,occ)&~me&~P.k[o],[&](int d){int r=rt(s,d);bool c=op>>d&1; if(!c&&r==M.rights&&M.ep<0)return;
      Pos X=P;u32&b=ty==5?X.k[t]:X.q[t][ty];b^=1u<<s|1u<<d;if(c)cap(X,d);emit(X,r,-1);});});}
  int fw=t?-W:W,last=t?0:H-1,home=t?H-2:1;
  each(P.p[t],[&](int s){
    auto land=[&](Pos&X,int d,int r,int ep){X.p[t]^=1u<<s; if(d/W==last){for(char ch:PROMO){Pos Y=X;int ty=ch=='N'?N:ch=='R'?R:ch=='Q'?Q:(LIGHT>>d&1)?LB:DB;Y.q[t][ty]|=1u<<d;emit(Y,r,-1);}}else{X.p[t]|=1u<<d;emit(X,r,ep);}};
    int d=s+fw; if(!(occ>>d&1)){Pos X=P;land(X,d,M.rights,-1);
      if(DBL&&s/W==home&&!(occ>>(d+fw)&1)){int e=d+fw;u32 nb=0;if(e%W)nb|=1u<<(e-1);if(e%W<W-1)nb|=1u<<(e+1);Pos X=P;land(X,e,M.rights,(P.p[o]&nb)?d:-1);}}
    each(Patt[t][s]&op&~P.k[o],[&](int d){Pos X=P;cap(X,d);land(X,d,rt(s,d),-1);});
    if(M.ep>=0&&(Patt[t][s]>>M.ep&1)){Pos X=P;X.p[o]&=~(1u<<(M.ep-fw));land(X,M.ep,M.rights,-1);}
  });
  if(M.rights>>t&1){int st=RH[t]>KH[t]?1:-1;bool ok=true;for(int s=KH[t]+st;s!=RH[t];s+=st)if(occ>>s&1)ok=false;
    if(ok&&!attacked(P,o,KH[t],occ)&&!attacked(P,o,KH[t]+st,occ)){Pos X=P;X.k[t]=1u<<(KH[t]+2*st);X.q[t][R]^=1u<<RH[t]|1u<<(KH[t]+st);emit(X,M.rights&~(1<<t),-1);}}
}
string fen(const Pos&P,int t,const Macro&M){string s;for(int r=H-1;r>=0;r--){for(int f=0;f<W;f++){int q=r*W+f;char c='.';for(int k=0;k<2;k++){if(P.p[k]>>q&1)c=k?'p':'P';if(P.k[k]>>q&1)c=k?'k':'K';for(int i=0;i<5;i++)if(P.q[k][i]>>q&1){c=TN[i][0];if(k)c=tolower(c);}}s+=c;}if(r)s+='/';}
  s+=t?" b":" w";s+=" r"+to_string(M.rights)+" ep"+to_string(M.ep);return s;}
typedef tuple<int,int,int,int,int,Key> Ord;
Ord ordOf(const Macro&M){int men=__builtin_popcount(M.key.wp|M.key.bp),pw=men;for(int c=0;c<2;c++)for(int i=0;i<5;i++)men+=M.n[c][i];int adv=0;each(M.key.wp,[&](int s){adv+=s/W;});each(M.key.bp,[&](int s){adv+=H-1-s/W;});
  return Ord(-men,-pw,adv,M.ep>=0?0:1,-__builtin_popcount(M.rights),M.key);}
map<Ord,Macro*> pend; unordered_map<Key,Macro*,KH_> look; u64 pendB=0,maxPend=0;
Macro* getM(const Key&k){static Key lk;static Macro*lm=0;if(lm&&lk==k)return lm;auto it=look.find(k);if(it!=look.end()){lk=k;return lm=it->second;}
  Macro*M=new Macro;M->key=k;M->build();M->ent=(u8*)calloc(M->size*2,1);if(!M->ent){fprintf(stderr,"OOM\n");exit(3);}pendB+=M->size*2;maxPend=max(maxPend,pendB);look[k]=M;pend[ordOf(*M)]=M;lk=k;lm=M;return M;}
void dropCache(){Key z{0,0,~0ull,~0u};(void)z;}
