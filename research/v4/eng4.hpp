// v4 engine: controlled states with typed regions (cells at knight's distance of a king belong to the region, hostile knights do not stop there)
// squares 0..63 = a1..h8; colour 0 white 1 black; kinds 0 Q 1 R 2 B 3 N; identity bit = colour*4+kind
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64; typedef unsigned char u8;
static inline int pc(u64 x){return __builtin_popcountll(x);} static inline int lz(u64 x){return __builtin_ctzll(x);}
#define FOR(z,m) for(u64 _q##z=(m);_q##z;_q##z&=_q##z-1) if(int z=lz(_q##z);true)
static const u64 DARK=0xAA55AA55AA55AA55ull, CORN=0x8100000000000081ull, ONE=1;
static const int DX[8]={1,0,-1,0,1,-1,-1,1},DY[8]={0,1,0,-1,1,1,-1,-1};
static u64 KNA[64],KA[64],WM[200],PAT[2][64]; static int nWM; static vector<int> LK[200]; static int RY[64][8][8],RL[64][8];
static inline u64 bb(int s){return ONE<<s;}
static void ini(){ static const int K[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
  for(int s=0;s<64;s++){KNA[s]=KA[s]=0; for(auto&k:K){int x=s%8+k[0],y=s/8+k[1]; if(x>=0&&y>=0&&x<8&&y<8)KNA[s]|=bb(y*8+x);}
    for(int d=0;d<8;d++){int x=s%8+DX[d],y=s/8+DY[d],n=0; if(x>=0&&y>=0&&x<8&&y<8)KA[s]|=bb(y*8+x); while(x>=0&&y>=0&&x<8&&y<8){RY[s][d][n++]=y*8+x;x+=DX[d];y+=DY[d];} RL[s][d]=n;}
    for(int c=0;c<2;c++){PAT[c][s]=0;int y=s/8+(c?-1:1); if(y>=0&&y<8)for(int dx=-1;dx<2;dx+=2)if(s%8+dx>=0&&s%8+dx<8)PAT[c][s]|=bb(y*8+s%8+dx);}}
  for(int r=0;r<2;r++){int W=r?3:4,H=r?4:3; for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){u64 m=0;for(int i=0;i<W;i++)for(int j=0;j<H;j++)m|=bb((y+j)*8+x+i);WM[nWM++]=m;}}
  for(int i=0;i<nWM;i++)for(int j=0;j<nWM;j++)if(i!=j&&pc(WM[i]&WM[j])>=9)LK[i].push_back(j);}
static string nm(int s){return string(1,'a'+s%8)+char('1'+s/8);} static int sq(const char*s){return (s[1]-'1')*8+s[0]-'a';}
static inline int dist(int a,int b){return max(abs(a%8-b%8),abs(a/8-b/8));}
static inline int OWN(int c){return 15<<(4*c);} static inline int cls(int c,int km){return km<<(4*c);}
static inline int ATT(int i,bool orth){return (orth?3:5)<<(4*(1-i));}// identities that attack king i along a line of this kind
static bool TYPED=true; // cells at knight's distance allowed in windows
static int NEEDT[2],NEEDI[2]; // largest number of slots of a colour in use: all, and those that need Q R N
struct St{ int K[2]; u64 P[2]; u64 F,U,R,X,mb; u64 sl[2],in; u8 id[64]; int nR,nT;
  // F frozen men (id = possible identities), mb perhaps empty; U squares that may hold hidden unknown men; R region; X squares kept out of the region; all other squares are empty
  // sl[c]: slots filled by own men of colour c, in: slots that need Q R N; nR, nT: bounds for the men on R, on R and U
  u64 kk()const{return bb(K[0])|bb(K[1]);} u64 pw()const{return P[0]|P[1];} u64 blk()const{return kk()|pw()|F;} u64 pass()const{return ~(blk()|U);} };
static string show(const St&S){string r;for(int y=7;y>=0;y--){for(int x=0;x<8;x++){int s=y*8+x;u64 b=bb(s);r+=s==S.K[0]?'K':s==S.K[1]?'k':S.P[0]&b?'P':S.P[1]&b?'p':S.F&b?(S.mb&b?'m':!(S.id[s]&0xF0)?'w':!(S.id[s]&15)?'b':'?'):S.R&b?'.':S.U&b?'u':'_';}r+='\n';}return r;}
struct Vis{u64 o[2],d[2],all;};
static inline Vis viss(const St&S){Vis v;u64 b=S.kk()|S.pw()|(S.F&~S.mb);v.all=0;for(int i=0;i<2;i++){v.o[i]=v.d[i]=0;int k=S.K[i];for(int e=0;e<8;e++)for(int j=0;j<RL[k][e];j++){u64 z=bb(RY[k][e][j]);if(b&z)break;(e<4?v.o:v.d)[i]|=z;}v.all|=v.o[i]|v.d[i];}return v;}
static bool safe(const St&S){ u64 kp=S.kk()|S.pw(); for(int i=0;i<2;i++){int k=S.K[i];for(int e=0;e<8;e++)for(int j=0;j<RL[k][e];j++){int q=RY[k][e][j];u64 z=bb(q); if(kp&z)break; if(S.F&z){if(S.id[q]&ATT(i,e<4))return false;if(!(S.mb&z))break;continue;} if((S.U|S.R)&z)return false;}
    FOR(z,S.F&KNA[k])if(S.id[z]&cls(1-i,8))return false;} return true;}
static bool pawnok(const St&S){FOR(z,S.P[0])if(PAT[0][z]&bb(S.K[1]))return false;FOR(z,S.P[1])if(PAT[1][z]&bb(S.K[0]))return false;return true;}
static inline int mx(const St&S,u64 R){return TYPED?max(pc(R&KNA[S.K[0]]),pc(R&KNA[S.K[1]])):0;}
static inline bool room(const St&S,int add=0){int r=pc(S.R);return r>=12&&S.nR+add<=r-8-mx(S,S.R);}
static inline u64 slide(int k,int s,u64 pass){if(k==3)return KNA[s];u64 d=0;for(int e=(k==2?4:0);e<(k==1?4:8);e++)for(int i=0;i<RL[s][e];i++){u64 b=bb(RY[s][e][i]);if(!(b&pass))break;d|=b;}return d;}
// squares where a man of colour c, kind k may stop (region squares included)
static inline u64 stops(const St&S,const Vis&v,int k,int c){int h=1-c;u64 r=S.pass();if(k==3)return r&~KNA[S.K[h]];if(k<2)r&=~v.o[h];if(k==0||k==2)r&=~v.d[h];return r;}
// all squares (occupied or not) from which a man reaches the region; stops outside
static u64 back(int k,u64 land,u64 R,u64 pass,u64 stop){u64 seen=land,fr=land,hit=0;while(fr){int s=lz(fr);fr&=fr-1;u64 a;if(k==3)a=KNA[s];else{a=0;for(int e=(k==2?4:0);e<(k==1?4:8);e++)for(int i=0;i<RL[s][e];i++){u64 b=bb(RY[s][e][i]);if(b&R)break;a|=b;if(!(b&pass))break;}}hit|=a;u64 n=a&stop&~R&~seen;seen|=n;fr|=n;}return hit;}
static u64 flood(int k,u64 from,u64 pass,u64 stop){u64 seen=from,fr=from;while(fr){int s=lz(fr);fr&=fr-1;u64 d=slide(k,s,pass)&stop&~seen;seen|=d;fr|=d;}return seen;}
static bool regrow(St&S){ Vis v=viss(S); u64 M=~(S.blk()|v.all|S.X),old=S.R; if(!TYPED)M&=~(KNA[S.K[0]]|KNA[S.K[1]]); bool f[200],vi[200]={0}; for(int i=0;i<nWM;i++)f[i]=!(WM[i]&~M); bool rm=!old||room(S);
  u64 best=0;int bs=-99; for(int i=0;i<nWM;i++)if(f[i]&&!vi[i]){u64 R=0;bool sh=!old;int st[200],n=0;st[n++]=i;vi[i]=1;while(n){int w=st[--n];R|=WM[w];if(!(WM[w]&~old))sh=true;for(int j:LK[w])if(f[j]&&!vi[j])vi[j]=1,st[n++]=j;} if(!rm&&(old&~R))sh=false; int sc=pc(R)-mx(S,R); if(sh&&sc>bs)bs=sc,best=R;}
  if(!best)return false; u64 lost=old&~best; S.nR=min(S.nT,S.nR+pc(S.U&best)); S.U=(S.U|lost)&~best; S.R=best; if(!old)S.nR=min(S.nR,pc(best)); return true;}
static void absorbU(St&S){ if(!room(S,1))return; Vis v=viss(S); while(S.U){ u64 ps=S.pass(),all=S.U; for(int c=0;c<2;c++)for(int k=0;k<4&&all;k++){u64 st=stops(S,v,k,c);u64 b=back(k,S.R&st,S.R,ps,st);if(k==3)b|=KNA[S.K[1-c]];all&=b;} if(!all)return; while(all){if(!room(S,1))return;u64 b=all&-all;all^=b;S.U&=~b;S.nR=min(S.nR+1,S.nT);} } }
static bool settle(St&S){ if(!regrow(S))return false; absorbU(S); return safe(S)&&!((S.R|S.U)&S.X&~0ull); }
static bool clear(St&S,u64 X){ X&=~S.F; if(!(X&~S.X)&&!((S.R|S.U)&X))return true; S.X|=X; return settle(S); }
static inline void usage(const St&S,int c){ u64 a=(S.sl[c]|KA[S.K[c]])&S.F; int t=pc(a),i=pc(a&S.in&S.sl[c]); NEEDT[c]=max(NEEDT[c],t);NEEDI[c]=max(NEEDI[c],i); }
static bool reach(const St&S,const Vis&v,int t,int c,int km){ u64 ps=S.pass(); for(int k=0;k<4;k++)if(km>>k&1){u64 st=stops(S,v,k,c);if(!(st>>t&1))return false;u64 po=ps&~S.R;if(!(flood(k,S.R&st,po,st&~S.R)>>t&1))return false;if(!(slide(k,t,po)&st&~S.R))return false;}return true;}
// a man of colour c, any kind of km, goes from the region to t
static bool put(St&S,int t,int c,int km){ if(S.F>>t&1||S.U>>t&1||(S.kk()|S.pw())>>t&1)return false; if(S.R>>t&1){u64 x0=S.X;if(!clear(S,bb(t)))return false;S.X=x0;/* t is empty and outside now */}
  Vis v=viss(S); if(!reach(S,v,t,c,km)){ u64 cand=(KA[t]|KNA[t])&S.R; bool ok=false; FOR(p,cand)if(!ok){St T=S;if(!clear(T,bb(p))||!(T.pass()>>t&1)||(T.R>>t&1))continue;Vis w=viss(T);if(reach(T,w,t,c,km)){T.X&=~bb(p)|S.X;S=T;ok=true;}} if(!ok)return false;}
  u64 b=bb(t);S.F|=b;S.mb&=~b;S.X&=~b;S.id[t]=cls(c,km);S.nR--;S.nT--;S.sl[c]|=b;S.sl[1-c]&=~b;if(km&4)S.in&=~b;else S.in|=b;usage(S,c);return settle(S);}
// the frozen man on z goes to the region (every identity in id[z] must have a path); the line behind him is cleared if needed
static bool rem(St&S,int z){ u64 b=bb(z); St T=S; T.F&=~b;T.mb&=~b; Vis v=viss(T); u64 V=v.all&~b&(S.R|S.U); if(V){u64 x0=S.X;if(!clear(S,V))return false;T=S;T.F&=~b;T.mb&=~b;T.X=x0;v=viss(T);} if(!safe(T)||!room(T,1))return false; u64 ps=T.pass();
  for(int c=0;c<2;c++)for(int k=0;k<4;k++)if(S.id[z]>>(4*c+k)&1){u64 st=stops(T,v,k,c);if(!(back(k,T.R&st,T.R,ps,st)>>z&1))return false;}
  if(!(S.mb&b))T.nT++; T.nR=min(T.nR+1,T.nT); T.sl[0]&=~b;T.sl[1]&=~b;T.in&=~b;T.id[z]=0; S=T; return settle(S);}
static int dirOf(int k,int s){for(int e=0;e<8;e++)if(RL[k][e]&&RY[k][e][0]==s)return e;return -1;}
// take the man z away; if he is locked, take one neighbour y of the same king out first and put an own man back on y
static bool remDeep(St&S,int z,int c){ St T=S; if(rem(T,z)){S=T;return true;} FOR(y,KA[S.K[c]]&S.F&~S.mb&~bb(z)&(KA[z]|KNA[z])){T=S;u64 x0=T.X;if(!rem(T,y))continue;if(!clear(T,bb(y))||!rem(T,z))continue;T.X=x0;if(!put(T,y,c,15)&&!put(T,y,c,11))continue;T.X=x0;if(settle(T)){S=T;return true;}} return false;}
static bool merge(St&A,const St&B){ if(A.F!=B.F||A.R!=B.R||A.X!=B.X)return false; A.U|=B.U;A.nR=max(A.nR,B.nR);A.nT=max(A.nT,B.nT);A.mb|=B.mb;FOR(z,A.F)A.id[z]|=B.id[z];A.in|=B.in;A.sl[0]|=B.sl[0];A.sl[1]|=B.sl[1];return true;}
static const int CLS[4]={15,11,8,3};
// neighbour z of king c: the identities in bad are replaced by an own man (class of km); separate plan for each identity
static bool exchange(St&S,int c,int z,int bad,const vector<int>&kms={15,11,8}){ bad&=S.id[z]; if(!bad)return true; if(!(S.F>>z&1))return false; int k=S.K[c],e=dirOf(k,z); if(e<0)return false; u64 x0=S.X;
  int good=S.id[z]&~bad; for(int km:kms){ St R0=S; bool first=true,ok=true; if(good||(S.mb>>z&1)){R0.id[z]=good;first=false; /* the case that nothing has to be done */ if(!good&&(S.mb>>z&1)){/* empty: fill */St T=S;T.F&=~bb(z);T.mb&=~bb(z);if(!put(T,z,c,km))continue;R0=T;}}
    for(int i=0;i<8&&ok;i++)if(bad>>i&1){ bool g=false; St best; for(int j=0;j<=RL[k][e]&&!g;j++)for(int sk=0;sk<(j?4:1)&&!g;sk++){ St T=S;T.id[z]=1<<i;T.mb&=~bb(z);int q=-1; if(j){if(j>=RL[k][e])break;q=RY[k][e][j];if((T.F|T.pw()|T.kk())>>q&1){j=99;break;}if(!put(T,q,c,CLS[sk]))continue;}
          if(!remDeep(T,z,c))continue; if(!clear(T,bb(z)))continue;T.X=x0; if(!put(T,z,c,km))continue; if(q>=0&&!rem(T,q))continue; T.X=x0; if(!settle(T))continue; best=T;g=true; }
      if(!g){ok=false;break;} if(first)R0=best,first=false;else if(!merge(R0,best))ok=false; }
    if(ok){S=R0;return true;} } return false;}
static bool attackedByPawn(const St&S,int c,int t){FOR(z,S.P[1-c])if(PAT[1-c][z]>>t&1)return true;return false;}
static int NODES; static string WHY;
// before the step: every line of king c on t must be fine.  depth first search over the ways to repair the first violation
static bool prep(St S,int c,int t,St&out,int depth){ if(--NODES<0)return false; int k=S.K[c]; 
  if((S.R|S.U)>>t&1){if(!clear(S,bb(t)))return false;}
  if(S.F>>t&1){ int e=dirOf(k,t); vector<St> cand; {St T=S;if(rem(T,t)&&clear(T,bb(t)))cand.push_back(T);} for(int j=1;j<RL[k][e]&&j<4;j++){int q=RY[k][e][j];if((S.F|S.pw()|S.kk())>>q&1)break;for(int km:CLS){St T=S;if(put(T,q,c,km)){if(remDeep(T,t,c)&&clear(T,bb(t)))cand.push_back(T);else if(exchange(T,c,t,255&~cls(c,8),{8})&&rem(T,t)&&clear(T,bb(t)))cand.push_back(T);break;}}}
    if(cand.empty()){St T=S;if(exchange(T,c,t,255&~cls(c,8),{8})&&rem(T,t)&&clear(T,bb(t)))cand.push_back(T);}
    for(auto&T:cand)if(prep(T,c,t,out,depth+1))return true; return false; }
  if(!clear(S,bb(t)))return false;
  int e0=dirOf(t,k); u64 kp=S.pw()|bb(S.K[1-c]);
  // first the frozen men that attack t
  FOR(z,S.F&KNA[t])if(S.id[z]&cls(1-c,8)){ int ow=KA[k]>>z&1?c:KA[S.K[1-c]]>>z&1?1-c:-1; if(ow<0)return false; if(!exchange(S,ow,z,cls(1-c,8)))return false; return prep(S,c,t,out,depth+1); }
  {u64 X=KNA[t]&~(S.F|kp|bb(k)); if((X&~S.X)||(X&(S.R|S.U))){St T=S;if(!clear(T,X))return false;S=T;}}
  for(int e=0;e<8;e++)if(e!=e0&&RL[t][e]){ u64 ray=0;int f=-1;bool bad=false; for(int j=0;j<RL[t][e];j++){int q=RY[t][e][j];if(kp>>q&1||q==k)break;if(S.F>>q&1){if(S.id[q]&ATT(c,e<4)){f=q;break;}if(!(S.mb>>q&1))break;continue;}if((S.R|S.U)>>q&1)bad=true;ray|=bb(q);}
    if(!bad&&f<0)continue; 
    vector<St> cand; int first=RY[t][e][0];
    if(f>=0){ St T=S; int ow=KA[k]>>f&1?c:KA[S.K[1-c]]>>f&1?1-c:-1; if(ow==c&&exchange(T,ow,f,ATT(c,e<4)))cand.push_back(T); if(ow==1-c){/* own man of the other king: a kind that does not attack */T=S;if(exchange(T,ow,f,ATT(c,e<4),{e<4?8:10,8}))cand.push_back(T);} }
    if(!(S.F>>first&1)){ for(int j=0;j<RL[t][e]&&j<3;j++){int q=RY[t][e][j];if((S.F|kp)>>q&1)break;bool g=false;for(int km:{15,11,8,3}){St T=S;if(put(T,q,c,km)){cand.push_back(T);g=true;break;}}if(g)break;} }
    if(bad){St T=S;if(clear(T,ray))cand.push_back(T);}
    for(auto&T:cand)if(prep(T,c,t,out,depth+1))return true; return false; }
  out=S; return true; }
// neighbours all occupied, nothing else frozen
static u64 nbr(const St&S,int i){return KA[S.K[i]]&~S.pw();}
static bool isnode(const St&S){u64 n=nbr(S,0)|nbr(S,1);return !(n&~S.F&~CORN)&&!(S.F&~n);}
static bool tidy(St&S){ for(int it=0;it<30;it++){ bool ch=false; S.X=0; if(!settle(S))return false; u64 n=nbr(S,0)|nbr(S,1);
    FOR(z,S.F&~n){St T=S;if(rem(T,z)){S=T;ch=true;}}
    int bs=-1;St B; for(int i=0;i<2;i++)FOR(z,nbr(S,i)&~S.F&~CORN)for(int km:{15,11,8,3}){St T=S;if(put(T,z,i,km)){int sc=pc(T.R)-2*pc(T.U)+(km==15?3:km==11?1:0);if(sc>bs)bs=sc,B=T;break;}}
    if(bs>=0){S=B;ch=true;} if(isnode(S))return true; if(!ch)return false; } return false; }
static bool closed(St&S,int a,int b,u64 pw,u64 pb){ memset(&S,0,sizeof S); S.K[0]=a;S.K[1]=b;S.P[0]=pw;S.P[1]=pb; if(dist(a,b)<2||((pw|pb)&(bb(a)|bb(b)))||!pawnok(S))return false; int n0=26-pc(pw|pb);
  for(int i=0;i<2;i++)FOR(z,nbr(S,i)){int e=dirOf(S.K[i],z);if(!(S.F>>z&1))S.id[z]=255;S.F|=bb(z);S.id[z]&=~ATT(i,e<4);if(CORN>>z&1)S.mb|=bb(z);}
  for(int i=0;i<2;i++)FOR(z,S.F&KNA[S.K[i]])S.id[z]&=~cls(1-i,8); FOR(z,S.F)if(!S.id[z])return false;
  S.nT=n0-pc(S.F&~S.mb);S.nR=S.nT; if(!regrow(S))return false; S.U=~(S.blk()|S.R|viss(S).all); if(!room(S))return false; absorbU(S); return safe(S);}
static bool kingstep(const St&S0,int c,int t,St&out,int nodes=60){ int o=S0.K[1-c]; if(dist(t,o)<2||S0.pw()>>t&1||attackedByPawn(S0,c,t))return false; NODES=nodes; St T; if(!prep(S0,c,t,T,0)){WHY="prep";return false;} int k=T.K[c]; 
  T.K[c]=t; if((T.R|T.U)&bb(k))return false; if(!safe(T)){WHY="unsafe after step\n"+show(T);return false;} T.X=0; if(!settle(T)){WHY="settle after step\n"+show(T);return false;} if(!tidy(T)){WHY="tidy\n"+show(T);return false;} out=T;return true;}
static bool pawnback(const St&S0,int c,int x,St&out){ int y=x+(c?8:-8); if(y<8||y>55||(S0.pw()|S0.kk())>>y&1)return false; if(PAT[c][y]&bb(S0.K[1-c]))return false; St S=S0; int k=-1; 
  if(S.F>>y&1){ int ow=KA[S.K[0]]>>y&1?0:1; St T=S; if(!rem(T,y)){ int e=dirOf(S.K[ow],y);bool g=false;for(int j=1;j<RL[S.K[ow]][e]&&!g;j++){int q=RY[S.K[ow]][e][j];if((S.F|S.pw()|S.kk())>>q&1)break;T=S;if((put(T,q,ow,11)||put(T,q,ow,3)||put(T,q,ow,8))&&remDeep(T,y,ow))g=true;} if(!g){T=S;if(!exchange(T,ow,y,255&~cls(ow,8),{8})||!rem(T,y))return false;} } S=T; }
  if(!clear(S,bb(y)))return false; // squares that become visible when the pawn leaves x
  St T=S;T.P[c]=(T.P[c]&~bb(x))|bb(y);T.R=T.U=0;u64 X=viss(T).all&~bb(x)&(S.R|S.U);if(X&&!clear(S,X))return false; (void)k;
  S.P[c]=(S.P[c]&~bb(x))|bb(y);S.X=0;if(!safe(S)||!settle(S)||!tidy(S))return false;out=S;return true;}
