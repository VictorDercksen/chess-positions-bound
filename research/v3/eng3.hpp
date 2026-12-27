// controlled states with pawns.  squares 0..63 = a1..h8; colour 0 white, 1 black; kinds 0 Q 1 R 2 B 3 N
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
static inline int pc(u64 x){return __builtin_popcountll(x);} static inline int lz(u64 x){return __builtin_ctzll(x);}
#define FOR(z,m) for(u64 _q##z=(m);_q##z;_q##z&=_q##z-1) if(int z=lz(_q##z);true)
static const u64 DARK=0xAA55AA55AA55AA55ull, CORN=0x8100000000000081ull, ONE=1;
static const int DX[8]={1,0,-1,0,1,-1,-1,1},DY[8]={0,1,0,-1,1,1,-1,-1};
static u64 KNA[64],KA[64],WM[200]; static int nWM; static vector<int> LK[200]; static int RY[64][8][8],RL[64][8];
static u64 PAT[2][64];// squares attacked by a pawn of colour c on s
static int FULL_[3]={3,8,11};
static inline u64 bb(int s){return ONE<<s;}
static void ini(){ static const int K[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
  for(int s=0;s<64;s++){KNA[s]=KA[s]=0; for(auto&k:K){int x=s%8+k[0],y=s/8+k[1]; if(x>=0&&y>=0&&x<8&&y<8)KNA[s]|=bb(y*8+x);}
    for(int d=0;d<8;d++){int x=s%8+DX[d],y=s/8+DY[d],n=0; if(x>=0&&y>=0&&x<8&&y<8)KA[s]|=bb(y*8+x); while(x>=0&&y>=0&&x<8&&y<8){RY[s][d][n++]=y*8+x;x+=DX[d];y+=DY[d];} RL[s][d]=n;}
    for(int c=0;c<2;c++){PAT[c][s]=0;int y=s/8+(c?-1:1); if(y>=0&&y<8)for(int dx=-1;dx<2;dx+=2)if(s%8+dx>=0&&s%8+dx<8)PAT[c][s]|=bb(y*8+s%8+dx);}}
  for(int r=0;r<2;r++){int W=r?3:4,H=r?4:3; for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){u64 m=0;for(int i=0;i<W;i++)for(int j=0;j<H;j++)m|=bb((y+j)*8+x+i);WM[nWM++]=m;}}
  for(int i=0;i<nWM;i++)for(int j=0;j<nWM;j++)if(i!=j&&pc(WM[i]&WM[j])>=9)LK[i].push_back(j);}
static string nm(int s){return string(1,'a'+s%8)+char('1'+s/8);} static int sq(const char*s){return (s[1]-'1')*8+s[0]-'a';}
// demand on own men.  For each side and each supply (i dark, j light bishops, 1..3 each): q = Q,R,N in use on slots (neighbour squares of the own king, shields), z = slots that hold bishops, r = bishops in the region.
// A slot that accepts every own man takes a bishop of its colour if one is in the region.
struct BK{u64 z[2][9];signed char r[2][9][2],q[2][9];};
struct Need{signed char t[2][9];void clr(){memset(t,0,sizeof t);}void mx(const Need&o){for(int c=0;c<2;c++)for(int i=0;i<9;i++)t[c][i]=max(t[c][i],o.t[c][i]);}int top()const{return 10*max(t[0][4],t[1][4])+t[0][4]+t[1][4];}};
static Need NEED;
static inline void bkreset(BK&B){memset(&B,0,sizeof B);for(int c=0;c<2;c++)for(int i=0;i<9;i++)B.r[c][i][0]=1+i/3,B.r[c][i][1]=1+i%3;}
static inline void bkput(BK&B,int c,int t,bool flex,bool count){int l=!(DARK>>t&1);for(int i=0;i<9;i++){if(flex&&B.r[c][i][l]>0)B.r[c][i][l]--,B.z[c][i]|=bb(t);else{B.q[c][i]++;if(count&&B.q[c][i]>NEED.t[c][i])NEED.t[c][i]=B.q[c][i];}}}
static inline void bkrem(BK&B,int c,int t){int l=!(DARK>>t&1);for(int i=0;i<9;i++){if(B.z[c][i]>>t&1)B.r[c][i][l]++,B.z[c][i]&=~bb(t);else B.q[c][i]--;}}
struct St{ BK bk; int K[2]; u64 P[2]; u64 F=0,U=0,R=0,D=0,L=0,mb=0;/* L (with U): squares that left R and may still hold men of R */ u64 col0=0,col1=0; u64 nk[2]={0,0}; u64 qrn=0,kn=0; signed char dp[2]={0,0};/* own men drawn from R since D is not empty */int n0=26,nb=99;/* nb: bound for the number of men on R and D */
  // D (part of U): squares of a former larger region, deliberately filled with men (lemma B+), they do not count as men of R
  // F frozen officers; col0/col1 known white/black; nk[i] known not to attack king i (on lines); qrn: kind known in {Q,R,N}; kn: knight; mb: perhaps empty
  u64 kk()const{return bb(K[0])|bb(K[1]);} u64 pw()const{return P[0]|P[1];} u64 blk()const{return kk()|pw()|F;} u64 pass()const{return ~(blk()|U);}
  int men()const{return min(n0-pc(F&~mb),nb);} };
static inline bool room(const St&S,int add=0){int r=pc(S.R);return r>=16&&S.men()+add<=r-8+pc(S.D);}
static string show(const St&S){string r;for(int y=7;y>=0;y--){for(int x=0;x<8;x++){int s=y*8+x;u64 b=bb(s);r+=s==S.K[0]?'K':s==S.K[1]?'k':S.P[0]&b?'P':S.P[1]&b?'p':S.F&b?(S.col0&b?'w':S.col1&b?'b':'?'):S.R&b?'.':S.U&b?'u':'_';}r+='\n';}return r;}
// squares seen by king i with blockers blk: orthogonal, diagonal
static inline void vis(const St&S,int i,u64&o,u64&d){o=d=0;u64 b=S.blk();int k=S.K[i];for(int e=0;e<8;e++)for(int j=0;j<RL[k][e];j++){u64 z=bb(RY[k][e][j]);if(b&z)break;(e<4?o:d)|=z;}}
static bool safe(const St&S){ u64 kk=S.kk(),p=S.pw(); for(int i=0;i<2;i++){int k=S.K[i];for(int e=0;e<8;e++)for(int j=0;j<RL[k][e];j++){u64 z=bb(RY[k][e][j]); if((kk|p)&z)break; if(S.F&z){if(!(S.nk[i]&z))return false;break;} if((S.U|S.R)&z)return false;}} return true;}
static bool pawnok(const St&S){u64 a=0;FOR(z,S.P[0])a|=PAT[0][z]; if(a&bb(S.K[1]))return false; a=0;FOR(z,S.P[1])a|=PAT[1][z]; return !(a&bb(S.K[0]));}
struct Vis{u64 o[2],d[2],all;}; static inline Vis viss(const St&S){Vis v;for(int i=0;i<2;i++)vis(S,i,v.o[i],v.d[i]);v.all=v.o[0]|v.d[0]|v.o[1]|v.d[1];return v;}
// squares on which a man of kind k, colour c may stop
static inline u64 stops(const St&S,const Vis&v,int k,int c){int h=1-c;u64 r=S.pass();if(k==3)return r&~KNA[S.K[h]];if(k<2)r&=~v.o[h];if(k==0||k==2)r&=~v.d[h];return r;}
static inline u64 slide(int k,int s,u64 pass){if(k==3)return KNA[s];u64 d=0;for(int e=(k==2?4:0);e<(k==1?4:8);e++)for(int i=0;i<RL[s][e];i++){u64 b=bb(RY[s][e][i]);if(!(b&pass))break;d|=b;}return d;}
static u64 flood(int k,u64 from,u64 pass,u64 stop){u64 seen=from,fr=from;while(fr){int s=lz(fr);fr&=fr-1;u64 d=slide(k,s,pass)&stop&~seen;seen|=d;fr|=d;}return seen;}
// squares z (occupied or not) from which a man of kind k reaches the set `from`
static u64 back(int k,u64 from,u64 pass,u64 stop){u64 seen=from,fr=from,hit=0;while(fr){int s=lz(fr);fr&=fr-1;u64 a;if(k==3)a=KNA[s];else{a=0;for(int e=(k==2?4:0);e<(k==1?4:8);e++)for(int i=0;i<RL[s][e];i++){u64 b=bb(RY[s][e][i]);a|=b;if(!(b&pass))break;}}hit|=a;u64 n=a&stop&~seen;seen|=n;fr|=n;}return hit|seen;}
static bool sharew(u64 A,u64 B){u64 M=A&B;for(int i=0;i<nWM;i++)if(!(WM[i]&~M))return true;return false;}
// region: linked free windows without kings, pawns, frozen men, seen squares, knight squares, X.  start: must share a window with the old region (any if there is none)
static int FS=2;
static bool regrow(St&S,u64 X=0){ Vis v=viss(S); u64 M=~(S.blk()|v.all|X|KNA[S.K[0]]|KNA[S.K[1]]),old=S.R; bool f[200],vi[200]={0}; for(int i=0;i<nWM;i++)f[i]=!(WM[i]&~M);
  u64 best=0; for(int i=0;i<nWM;i++)if(f[i]&&!vi[i]){u64 R=0;bool sh=!old;int st[200],n=0;st[n++]=i;vi[i]=1;while(n){int w=st[--n];R|=WM[w];if(!(WM[w]&~old))sh=true;for(int j:LK[w])if(f[j]&&!vi[j])vi[j]=1,st[n++]=j;} if(sh&&pc(R)>pc(best))best=R;}
  if(!best)return false; u64 XX=X|v.all,gone=old&~best; bool bp=S.men()<=pc(old&~XX)-8+pc(S.D); /* lemma B+ : XX is emptied, the rest of the lost squares is filled; otherwise the lost squares are left with unknown men */
  S.nb+=pc(S.U&~S.D&best); if(bp){/* only as many squares as needed are filled (room for FS more men is kept), the others are emptied with XX */
    u64 cand=gone&~XX,fill=0;int f=S.men()+FS-(pc(old&best)-8+pc(S.D&~best));if(f>=pc(cand))fill=cand;else while(f-->0){int bz=-1,bs=99;FOR(z,cand&~fill){int q=pc(KA[z]&(cand|best)&~fill);if(q<bs)bs=q,bz=z;}fill|=bb(bz);}
    S.D=(S.D|fill)&~best;S.U=((S.U&~gone)|fill|S.D)&~best;S.L=(S.L|fill)&S.U;}else{S.D&=~best;S.U=(S.U|gone)&~best;S.L=(S.L|gone)&S.U;} S.R=best; return true;}
static u64 canleave(const St&S,const Vis&v,u64 all){u64 ps=S.pass();for(int c=0;c<2;c++)for(int k=0;k<4&&all;k++)all&=back(k,S.R,ps,stops(S,v,k,c)&~S.R);return all;}
static int SLACK=0;
static void absorbU(St&S){ if(!room(S))return; Vis v=viss(S); while(S.U){u64 a=canleave(S,v,S.U&~S.D); if(a){while(a&&room(S,1+SLACK)){u64 b=a&-a;a^=b;S.U&=~b;S.nb++;}if(a)return;continue;} if(!S.D||!room(S,2))return; a=canleave(S,v,S.D);if(!a)return;while(a&&room(S,2)){u64 b=a&-a;a^=b;S.D&=~b;S.U&=~b;}}}
static bool settle(St&S,u64 X=0){if(X&S.R&&S.R){St T=S;if(regrow(T,0)&&room(T)&&safe(T))S=T;}/* first grow, then give up X */ if(!regrow(S,X)||!room(S))return false;absorbU(S);return safe(S);}
static inline bool left(const St&S){return S.L&S.U;}
static inline void dpz(St&S){S.L&=S.U;if(!S.L)S.dp[0]=S.dp[1]=0;}
static int DPL=1;/* men that one side may draw while filled squares D exist: one; two if a man of this side comes back at once */
static inline int slotOwner(const St&S,int z){if(S.col0>>z&1)return 0;if(S.col1>>z&1)return 1;if(CORN>>z&1)return -1;if(KA[S.K[0]]>>z&1)return 0;if(KA[S.K[1]]>>z&1)return 1;return -1;}
// kinds possible for the frozen man on z if his colour is co
static int kinds(const St&S,int z,int co){u64 b=bb(z);if(S.kn&b)return 8;int m=S.qrn&b?0b1011:15;int i=1-co;if(S.nk[i]&b){int dx=abs(z%8-S.K[i]%8),dy=abs(z/8-S.K[i]/8);if(!dx||!dy)m&=~3;else if(dx==dy)m&=~5;}return m;}
// remove the frozen man z into the region; squares of X are kept out of the region
static bool removeF(St&S,int z,u64 X=0,string*why=0,int stayc=-1,int staym=0){ u64 b=bb(z); St T=S; T.F&=~b; 
  Vis v=viss(T); u64 V=v.all&~b; if(V&(S.R|S.U)){St Q=S; if(!regrow(Q,X|V))return false; if(!room(Q))return false; absorbU(Q); if(Q.U&V)return false; S=Q; T=S; T.F&=~b;}
  if(!room(T))return false; if(!safe(T)){if(why)*why="unsafe after removing "+nm(z);return false;}
  v=viss(T); u64 ps=T.pass(); for(int c=0;c<2;c++)if(!((c?S.col0:S.col1)&b)){int m=kinds(S,z,c);if(c==stayc)m&=~staym;for(int k=0;k<4;k++)if(m>>k&1)if(!(back(k,T.R,ps,stops(T,v,k,c)&~T.R)>>z&1))return false;}
  {int ow=slotOwner(S,z);if(ow>=0&&!(S.mb&b))bkrem(T.bk,ow,z);dpz(T);int kc=S.col0&b?0:S.col1&b?1:-1;if(kc>=0&&left(T))T.dp[kc]--;}
  T.mb&=~b;T.qrn&=~b;T.kn&=~b;T.col0&=~b;T.col1&=~b;T.nk[0]&=~b;T.nk[1]&=~b; S=T; S.nb++; return true;}
// put a man of colour c and any kind of km from the region on t
static bool reach(const St&S,int t,int c,int km){ if(!(S.pass()>>t&1)||(S.R>>t&1))return false; Vis v=viss(S);u64 ps=S.pass(); for(int k=0;k<4;k++)if(km>>k&1){u64 st=stops(S,v,k,c);if(!(st>>t&1))return false;if(!(flood(k,S.R,ps,st)>>t&1))return false;if(!(slide(k,t,ps&~S.R)&st&~S.R))return false;}return true;}
static bool put(St&S,int t,int c,int km,u64 X=0){ if(!reach(S,t,c,km)){// give up one region square as a shuttle square
    if(!(S.pass()>>t&1)||(S.R>>t&1))return false; u64 cand=(KA[t]|KNA[t])&S.R; bool ok=false; FOR(p,cand)if(!ok){St T=S;if(!settle(T,X|bb(p))||!(T.pass()>>p&1)||!(T.pass()>>t&1))continue;if(reach(T,t,c,km)){S=T;ok=true;}} if(!ok)return false;}
  dpz(S);if(left(S)){if(S.dp[1-c]>0||S.dp[c]+1>DPL)return false;S.dp[c]++;}
  u64 b=bb(t);S.nb--;S.F|=b;(c?S.col1:S.col0)|=b;S.nk[c]|=b;S.nk[1-c]&=~b;if(!(km&4))S.qrn|=b;if(km==8)S.kn|=b;bkput(S.bk,c,t,km&4,true);return settle(S,X);}
static int dirOf(int k,int s){for(int e=0;e<8;e++)if(RL[k][e]&&RY[k][e][0]==s)return e;return -1;}
// doors.  DOORM[z]: kinds (bit colour*4+kind) for which a man on z (locked, or in a corner next to a king, perhaps absent) has been seen to leave for the region in some state
static int DOORM[64];
static u64 oddcorners(const St&S){u64 r=0;for(int i=0;i<2;i++)r|=KA[S.K[i]]&CORN&S.F;return r;}
static void doors(const St&S0){ FOR(z,oddcorners(S0)|S0.U){ u64 b=bb(z); St T=S0; if(T.F&b){T.F&=~b;if(!room(T)||!safe(T))continue;} Vis v=viss(T);u64 ps=T.pass();for(int c=0;c<2;c++)for(int k=0;k<4;k++)if(!(DOORM[z]>>(c*4+k)&1)&&(back(k,T.R,ps,stops(T,v,k,c)&~T.R)>>z&1))DOORM[z]|=1<<(c*4+k);}}
static bool dooropen(const St&S,int z){int need=0;for(int c=0;c<2;c++)if(!((c?S.col0:S.col1)>>z&1)){int m=S.F>>z&1?kinds(S,z,c):15;if(KNA[S.K[1-c]]>>z&1)m&=~8;need|=m<<(4*c);}return !(need&~DOORM[z]);}
static void takeout(St&S,int z){u64 b=bb(z);S.F&=~b;S.mb&=~b;S.qrn&=~b;S.kn&=~b;S.col0&=~b;S.col1&=~b;S.nk[0]&=~b;S.nk[1]&=~b;}
// park any man (either colour, any kind that fits the square colour) on a hidden square outside the region
static u64 PARKED=0;
static bool parkAny(St&S,u64 X){ if(pc(S.R)<20)return false; Vis v=viss(S); u64 c0=S.pass()&~S.R&~X&~v.all&~KNA[S.K[0]]&~KNA[S.K[1]]; if(!c0)return false; u64 ps=S.pass(),ok=c0;
  for(int c=0;c<2&&ok;c++)for(int k=0;k<4&&ok;k++){u64 st=stops(S,v,k,c)&~S.R,fl=flood(k,S.R,ps,st)&ok,g=0;FOR(z,fl)if(slide(k,z,ps&~S.R)&st)g|=bb(z); if(k==2)g=0,g|=0; ok&=(k==2?~0ull:g);} 
  if(!ok)return false; int bz=-1,bs=99;FOR(z,ok){int sc=pc(KA[z]&c0)+pc(KA[z]&S.R);if(sc<bs)bs=sc,bz=z;} S.F|=bb(bz);PARKED|=bb(bz); if(!safe(S)){S.F&=~bb(bz);return false;} S.nb--; return true;}
static bool unpark(St&S){ for(bool ch=true;ch;){ch=false;FOR(z,PARKED&S.F){St T=S;if(removeF(T,z)&&settle(T)){S=T;ch=true;}}} return !(PARKED&S.F);}
// replace the man on s, a neighbour of king c, by an own man of kind in km.  stay: an own man of such a kind that is already there simply stays, so only the others must be able to leave
static u64 nbrs(const St&S,int i);static bool isowned(const St&S,int i,int z);
static bool exchange(St&S,int c,int s,int km,bool stay);static u64 NLOG=0;/* squares whose man may have been changed on the side (superset) */static int NTMP[2]={0,0},DEPTH=0,NEUT[2]={0,0};static bool NEUTOK=true,NCAND=false;
// the first frozen man behind s on the line of king c, if he is an own man of the other king that might attack: change him for a kind that does not
static bool neutralize(St&S,int c,int s){ int k=S.K[c],e=dirOf(k,s); u64 stop=S.blk(); for(int j=1;j<RL[k][e];j++){int z=RY[k][e][j];if(!(stop>>z&1))continue; if(!(S.F>>z&1)||(S.nk[c]>>z&1))return true; if(!isowned(S,1-c,z)||DEPTH)return false; NCAND=true;if(!NEUTOK)return false; DEPTH++;int km=e<4?8:0b1010;bool ok=exchange(S,1-c,z,km,true);DEPTH--; if(!ok)return false; S.nk[c]|=bb(z);NLOG|=bb(z);NTMP[1-c]+=e<4?1:10;return true;} return true;}
static bool exch1(St&S0,int c,int s,int km,bool stay){ St S=S0;int nt[2]={NTMP[0],NTMP[1]};{St N=S0;if(neutralize(N,c,s))S=N;} int k=S.K[c],e=dirOf(k,s); static const int SK[3]={0b1011,0b0011,0b1000};
  for(int j=0;j<RL[k][e];j++)for(int sk=0;sk<(j?(km==8?2:3):1);sk++){ St T=S; int q=-1; if(j){q=RY[k][e][j]; if(!(T.pass()>>q&1))return false; if(T.R>>q&1){if(!settle(T,bb(q))||!(T.pass()>>q&1)||(T.R>>q&1))break;} if(!put(T,q,c,SK[sk]))continue;}
    if(!removeF(T,s,0,0,stay?c:-1,km))continue; if(!settle(T))continue; {St D=T;for(int l=0;l<2;l++)doors(D);}
    {DPL=q>=0?2:1;bool g=put(T,s,c,km);DPL=1;if(!g)continue;} if(q>=0&&(!removeF(T,q)||!settle(T)))continue; S0=T; return true;}
  NTMP[0]=nt[0];NTMP[1]=nt[1];return false;}
static bool exchange0(St&S,int c,int s,int km,bool stay);
static bool exchange(St&S,int c,int s,int km,bool stay){ if(!NEUTOK)return exchange0(S,c,s,km,stay); NEUTOK=false;NCAND=false;bool r=exchange0(S,c,s,km,stay);bool nc=NCAND;NEUTOK=true;NCAND=nc; if(r||!nc)return r; return exchange0(S,c,s,km,stay);}
static bool exchange0(St&S,int c,int s,int km,bool stay){ u64 sv=PARKED; int k=S.K[c],e=dirOf(k,s);u64 X=bb(s);for(int j=1;j<RL[k][e];j++)X|=bb(RY[k][e][j]); 
  St P=S;PARKED=0; for(int np=0;np<=3;np++){ if(np&&!parkAny(P,X))break; St T=P; if(exch1(T,c,s,km,stay)&&unpark(T)){S=T;PARKED=sv;return true;}
    // with one own neighbour of the same king taken out meanwhile
    FOR(y,nbrs(S,c)&~bb(s))if(isowned(P,c,y)){T=P;neutralize(T,c,y);if(removeF(T,y)&&settle(T)&&exch1(T,c,s,km,stay)&&(put(T,y,c,15)||(NLOG|=bb(y),put(T,y,c,0b1011)))&&unpark(T)){S=T;PARKED=sv;return true;}}}
  PARKED=sv;return false;}
static u64 nbrs(const St&S,int i){return KA[S.K[i]]&~S.pw();}
static bool isowned(const St&S,int i,int z){return (S.F>>z&1)&&((i?S.col1:S.col0)>>z&1)&&!(S.mb>>z&1);}
// all neighbours occupied by neutral unknown men -> own men
// let locked men and men in corners next to a king leave through doors: while an own neighbour is exchanged
static bool freeAll(St&S){ bool any=false; for(bool pr=true;pr;){pr=false; if(!(oddcorners(S)|S.U))return any; memset(DOORM,0,sizeof DOORM); doors(S); auto chk=[&](){bool f=false;FOR(z,oddcorners(S)|S.U)if(dooropen(S,z)&&room(S,(S.F|S.D)>>z&1)){if(S.F>>z&1)takeout(S,z),S.nb++;else{if(!(S.D>>z&1))S.nb++;S.U&=~bb(z),S.D&=~bb(z);}f=true;}return f;};
    bool f=chk(); for(int i=0;i<2&&!f;i++)FOR(y,nbrs(S,i)&S.F&~CORN)if(!f){for(int all=0;all<2;all++){{St T=S;exchange(T,i,y,0b1011,false);}}f=chk();} if(f){pr=any=true;if(!settle(S))return any;}} return any;}
// all neighbours occupied by neutral unknown men -> own men
static bool toOwn(St&S){ bool pr=true; while(pr){pr=false;for(int i=0;i<2;i++)FOR(z,nbrs(S,i))if((S.F>>z&1)&&!isowned(S,i,z)&&!(CORN>>z&1)){St T=S;NTMP[0]=NTMP[1]=0;if(exchange(T,i,z,15,true)||exchange(T,i,z,0b1011,true)){S=T;pr=true;NEUT[0]+=NTMP[0];NEUT[1]+=NTMP[1];}} if(freeAll(S))pr=true;}
  for(int i=0;i<2;i++)FOR(z,nbrs(S,i)){if(CORN>>z&1){if(S.F>>z&1)return false;}else if(!isowned(S,i,z))return false;} return true;}
// all positions with kings a,b, pawns, all neighbours (corners excepted) occupied by men that do not attack their king; own = by own Q,R,N
static bool NORM=true;// node start: bishops stand on neighbour squares where possible (allowed if every neighbour can be exchanged for every own man)
static bool closed(St&S,int a,int b,u64 pw,u64 pb,bool own){ S=St();bkreset(S.bk);S.K[0]=a;S.K[1]=b;S.P[0]=pw;S.P[1]=pb;S.n0=26-pc(pw|pb); if(KA[a]&(KA[b]|bb(b)))return false; if(!pawnok(S))return false;
  u64 em=0; for(int i=0;i<2;i++)FOR(z,nbrs(S,i)){u64 q=bb(z);if(own&&(CORN&q)){em|=q;continue;}S.F|=q;S.nk[i]|=q;if(CORN&q)S.mb|=q;else{if(own)(i?S.col1:S.col0)|=q;bkput(S.bk,i,z,own&&NORM,false);}}
  if(!regrow(S))return false; S.U=~(S.blk()|S.R|em); if(!room(S))return false; absorbU(S); if(!safe(S))return false; if(own)freeAll(S); return true;}
// pawn of colour c moves x -> y (either direction, one square).  start: node with own neighbours; end: node
static bool pawnstep(St&S,int c,int x,int y,bool finish=true){ if(y<8||y>55||(S.pw()|S.kk())>>y&1)return false; u64 bx=bb(x),by=bb(y); if(PAT[c][y]&bb(S.K[1-c]))return false;
  if(S.F&by){if(S.mb&by)return false;if(!removeF(S,y,by))return false;}
  St T=S;T.P[c]=(T.P[c]&~bx)|by;T.U=0;T.R=0;Vis v=viss(T); u64 X=(v.all&~bx)|by; if((S.R|S.U)&X){if(!settle(S,X))return false;if((S.R|S.U)&X)return false;} else if(!settle(S,X))return false;
  S.P[c]=(S.P[c]&~bx)|by; if(!safe(S)||!settle(S))return false;
  if(finish)for(int i=0;i<2;i++)if(KA[S.K[i]]>>x&1){if(CORN>>x&1)continue;if((S.F>>x&1))continue;if(!put(S,x,i,15)&&!put(S,x,i,0b1011))return false;}
  return settle(S);}
// king c steps to t
static bool kingstep(St&S,int c,int t){ struct NG{bool o;NG(){o=NEUTOK;NEUTOK=false;}~NG(){NEUTOK=o;}} ng; int k=S.K[c],o=S.K[1-c]; if(!(KA[k]>>t&1)||(S.pw()>>t&1)||(KA[t]&(KA[o]|bb(o))))return false; u64 pa=0;FOR(z,S.P[1-c])pa|=PAT[1-c][z]; if(pa>>t&1)return false;
  bool tc=CORN>>t&1; if(S.F>>t&1){ if(tc)return false; if(!exchange(S,c,t,8,true))return false; } else if(!tc)return false;
  vector<int> N; FOR(z,KA[t]&~KA[k]&~bb(k)&~S.pw()) N.push_back(z); sort(N.begin(),N.end()); St B; bool ok=false;
  do{St W=S;bool g=true;for(int z:N){if(W.F>>z&1){g=isowned(W,c,z);if(!g)break;continue;} if(CORN>>z&1){if(W.R>>z&1||W.U>>z&1){g=settle(W,bb(z))&&(W.pass()>>z&1);}if(!g)break;continue;} if((W.R|W.U)>>z&1)if(!settle(W,bb(z))||!(W.pass()>>z&1)){g=false;break;} if(!put(W,z,c,15)&&!put(W,z,c,0b1011)){g=false;break;}} if(g){B=W;ok=true;break;}}while(next_permutation(N.begin(),N.end())); if(!ok)return false; S=B;
  u64 X=KNA[t]|bb(t); if(S.F>>t&1){if(!removeF(S,t,X))return false;} if(!settle(S,X)||((S.U|S.R)&X))return false;
  // hostile men on knight squares of t among the frozen ones: only men of the other king's neighbourhood
  if(S.F&KNA[t]&~(c?S.col1:S.col0))return false; S.K[c]=t; { // neutrality for the new place: own men are neutral
    FOR(z,S.F&(c?S.col1:S.col0))S.nk[c]|=bb(z); } if(!safe(S))return false; if(!settle(S))return false;
  auto olds=[&](){for(bool ch=true;ch;){ch=false;FOR(z,KA[k]&S.F&~KA[t]&~KA[o]){St T=S;if(removeF(T,z)&&settle(T)){S=T;ch=true;}}}};
  if(!(CORN>>k&1)){St T=S; olds(); if(!put(S,k,c,15)&&!put(S,k,c,0b1011)){ S=T; if(!put(S,k,c,15)&&!put(S,k,c,0b1011)){ if(!put(S,k,c,8))return false; olds(); if(!exchange(S,c,k,15,false)&&!exchange(S,c,k,0b1011,false))return false; /* the knight goes back to the region */ } } }
  olds(); if(KA[k]&S.F&~KA[t]&~KA[o])return false; return settle(S);}
static bool exAll(const St&S){for(int i=0;i<2;i++)FOR(z,nbrs(S,i)&S.F&~CORN){St T=S;if(!exchange(T,i,z,15,false))return false;}return true;}
// is S a state of the node of its kings and pawns
static bool isnode(const St&S){if(left(S))return false;/* all men are at hand again */for(int i=0;i<2;i++)FOR(z,nbrs(S,i)){if(CORN>>z&1){if((S.F|S.U|S.R)>>z&1)return false;}else if(!isowned(S,i,z))return false;} if(S.F&~(KA[S.K[0]]|KA[S.K[1]]))return false; St N;if(!closed(N,S.K[0],S.K[1],S.P[0],S.P[1],true))return false;return sharew(N.R,S.R);}
