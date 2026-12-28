// v4 engine, second version: knowledge states.  Every square outside the region carries the set of men that may stand there; every step may depend on the man that is there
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

static int NEEDT[2],NEEDI[2],T0=26; static long BUDGET=0;
struct Bk{u64 in[2],m8[2],m3[2];/* squares counted for colour c; men of class 8, 3 */u64 z[2][9];signed char r[2][9][2],q[2][9],n8[2],n3[2];};
struct Use{signed char q[2][9],n8[2],n3[2];/* at arrival: own bishops (dark*3+light) that are still out, men of class 8 and 3 that are still out */signed char o[2][9],o8[2],o3[2];void clr(){memset(this,0,sizeof *this);}void mx(const Use&o){for(int c=0;c<2;c++){for(int i=0;i<9;i++)q[c][i]=max(q[c][i],o.q[c][i]);n8[c]=max(n8[c],o.n8[c]);n3[c]=max(n3[c],o.n3[c]);}}int top()const{return 10*max(q[0][4],q[1][4])+q[0][4]+q[1][4];}};
static Use USE;static bool ule(const Use&a,const Use&b){for(int c=0;c<2;c++){for(int i=0;i<9;i++)if(a.q[c][i]>b.q[c][i]||a.o[c][i]/3>b.o[c][i]/3||a.o[c][i]%3>b.o[c][i]%3)return false;if(a.n8[c]>b.n8[c]||a.n3[c]>b.n3[c]||a.o8[c]>b.o8[c]||a.o3[c]>b.o3[c])return false;}return true;}
static void uput(FILE*f,const Use&u){for(int c=0;c<2;c++){for(int i=0;i<9;i++)fprintf(f," %d",u.q[c][i]);fprintf(f," %d %d",u.n8[c],u.n3[c]);for(int i=0;i<9;i++)fprintf(f," %d",u.o[c][i]);fprintf(f," %d %d",u.o8[c],u.o3[c]);}}
static Use uget(istream&f){Use u;int x;for(int c=0;c<2;c++){for(int i=0;i<9;i++)f>>x,u.q[c][i]=x;f>>x;u.n8[c]=x;f>>x;u.n3[c]=x;for(int i=0;i<9;i++)f>>x,u.o[c][i]=x;f>>x;u.o8[c]=x;f>>x;u.o3[c]=x;}return u;}
// both demands one after the other, all men at hand again in between or the bookkeeping going on: the reserve of the one is kept during the other
static Use comb(const Use&a,const Use&b){Use r=b;for(int c=0;c<2;c++){r.n8[c]=max(a.n8[c],b.n8[c]);r.n3[c]=max(a.n3[c],b.n3[c]);int da=r.n8[c]-a.n8[c]+r.n3[c]-a.n3[c],db=r.n8[c]-b.n8[c]+r.n3[c]-b.n3[c];for(int i=0;i<9;i++)r.q[c][i]=max(a.q[c][i]?a.q[c][i]+da:0,b.q[c][i]?b.q[c][i]+db:0);}return r;}
// b follows a, but the men that are still out after a are not at hand at the start of b
static Use compo(const Use&a,const Use&b0){Use b=b0;for(int c=0;c<2;c++){for(int i=0;i<9;i++){int j=(i/3-a.o[c][i]/3)*3+(i%3-a.o[c][i]%3);b.q[c][i]=b0.q[c][j];b.o[c][i]=b0.o[c][j];}if(b0.n8[c])b.n8[c]=b0.n8[c]+a.o8[c];if(b0.n3[c])b.n3[c]=b0.n3[c]+a.o3[c];}/* reserves that are out count among the men in use at the start of b */Use r=a;Use t=b;for(int c=0;c<2;c++){r.n8[c]=max(a.n8[c],b.n8[c]);r.n3[c]=max(a.n3[c],b.n3[c]);int da=r.n8[c]-a.n8[c]+r.n3[c]-a.n3[c],db=r.n8[c]-b.n8[c]+r.n3[c]-b.n3[c];for(int i=0;i<9;i++)r.q[c][i]=max(a.q[c][i]?a.q[c][i]+da:0,t.q[c][i]?t.q[c][i]+db:0);/* fewer bishops used is always possible */for(int i=0;i<9;i++){int v=r.q[c][i];for(int d=0;d<=i/3;d++)for(int l=0;l<=i%3;l++)v=min<int>(v,r.q[c][d*3+l]);r.q[c][i]=v;}for(int i=0;i<9;i++)r.o[c][i]=0;r.o8[c]=r.o3[c]=0;}return r;}
static signed char QA[2][9][3][3];// largest number of QRN in use when a men of class 8 and b men of class 3 are out
static void useclr(){USE.clr();memset(QA,0,sizeof QA);}
// reserve men of class 8 and 3 that are not out at the moment must stay on R
static void usefin(){for(int c=0;c<2;c++)for(int i=0;i<9;i++){int v=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(QA[c][i][a][b])v=max(v,QA[c][i][a][b]+max(0,USE.n8[c]-a)+max(0,USE.n3[c]-b));USE.q[c][i]=v;}}
static void useout(const Bk&B){for(int c=0;c<2;c++){for(int i=0;i<9;i++)USE.o[c][i]=max(0,i/3-B.r[c][i][0])*3+max(0,i%3-B.r[c][i][1]);USE.o8[c]=B.n8[c];USE.o3[c]=B.n3[c];}}
static u64 NORMZ[2]={0,0};// neighbour squares on which an own bishop can be put before a step
// squares from which a bishop can never move: all diagonal neighbours are pawns or outside the board (only edge squares, at most 3 pawns)
static inline u64 dbx(u64 pw){static const u64 FA=0x0101010101010101ull,FH=0x8080808080808080ull,ED=0xFF818181818181FFull;if(!pw)return 0;u64 np=~pw;/* squares with a free diagonal neighbour */u64 fr=((np&~FA)<<7)|((np&~FH)<<9)|((np&~FH)>>7)|((np&~FA)>>9);return ED&~fr;}
struct St{ Bk bk; int K[2]; u64 P[2]; u64 O,mb,R,X,kp,ct,D; signed char dp[2]; u64 sl[2],in; u8 id[64]; int nR; u64 BL=0; u64 ls=0;/* squares given up without room (lemma E not applicable): unknown men of the region may stand there */u64 mv=0;/* cells of the region whose men may have been moved */u64 em[2]={0,0},tm[2]={0,0};/* tm[c]: all knight squares of the target of the step that king c prepares (C3 ii) */ // em[c]: further cells masked for hostile knights of king c (knight squares of the target of a king step, added one by one)
  u64 kn(int c)const{return KNA[K[c]]|em[c];}
  // O: squares outside R that may hold a man (id = possible identities), mb: perhaps empty, kp: may not be swallowed by the region; everything else outside R is empty.  X: kept out of the region.  nR: bound for the men on R.  ct: squares whose man is already counted in nR.  D: squares that were filled on purpose when the region shrank (lemma B+), dp: men a side has drawn from R since then
  u64 kk()const{return bb(K[0])|bb(K[1]);} u64 pw()const{return P[0]|P[1];} u64 blk()const{return kk()|pw()|O;} u64 pass()const{return ~blk();} u64 cert()const{return O&~mb;} int nT()const{return T0-pc(cert());} };
static string show(const St&S){string r;for(int y=7;y>=0;y--){for(int x=0;x<8;x++){int s=y*8+x;u64 b=bb(s);int c=0;if(S.O&b){int i=S.id[s];bool m=S.mb&b;c=!(i&0xF0)?'W':!(i&15)?'B':'X';if(i==1<<7||i==1<<3)c=i==8?'N':'H';if(m)c=c=='W'?'w':c=='B'?'b':c=='N'?'n':c=='H'?'h':'x';}r+=s==S.K[0]?'K':s==S.K[1]?'k':S.P[0]&b?'P':S.P[1]&b?'p':c?c:S.R&b?'.':'_';}r+='\n';}return r;}
static inline void bkclr(Bk&B,int t){int l=!(DARK>>t&1);u64 b=bb(t);for(int c=0;c<2;c++)if(B.in[c]&b){B.in[c]&=~b;if(B.m8[c]&b)B.n8[c]--,B.m8[c]&=~b;if(B.m3[c]&b)B.n3[c]--,B.m3[c]&=~b;for(int i=0;i<9;i++){if(B.z[c][i]&b)B.r[c][i][l]++,B.z[c][i]&=~b;else B.q[c][i]--;}}}
struct Vis{u64 o[2],d[2],all,end;};// all: visible squares that are empty or perhaps empty; end: men at the end of a king line
static inline Vis viss(const St&S){Vis v;u64 b=S.kk()|S.pw()|S.cert();v.all=v.end=0;for(int i=0;i<2;i++){v.o[i]=v.d[i]=0;int k=S.K[i];for(int e=0;e<8;e++)for(int j=0;j<RL[k][e];j++){u64 z=bb(RY[k][e][j]);if(b&z){v.end|=z&S.O;break;}(e<4?v.o:v.d)[i]|=z;}v.all|=v.o[i]|v.d[i];}return v;}
static bool safe(const St&S){ u64 kp=S.kk()|S.pw(); for(int i=0;i<2;i++){int k=S.K[i];for(int e=0;e<8;e++)for(int j=0;j<RL[k][e];j++){int q=RY[k][e][j];u64 z=bb(q); if(kp&z)break; if(S.O&z){if(S.id[q]&ATT(i,e<4))return false;if(!(S.mb&z))break;continue;} if(S.R&z)return false;}
    FOR(z,S.O&KNA[k])if(S.id[z]&cls(1-i,8))return false;} return true;}
static bool pawnok(const St&S){FOR(z,S.P[0])if(PAT[0][z]&bb(S.K[1]))return false;FOR(z,S.P[1])if(PAT[1][z]&bb(S.K[0]))return false;return true;}
static inline int ucells(const St&S,u64 R){return pc(R&~S.kn(0)&~S.kn(1));}
static inline bool room(const St&S,int add=0){return pc(S.R)>=15&&min(S.nR,S.nT())+add<=ucells(S,S.R)-8;}// lemma C: add = 1 (man that enters), lemma D: add = 1 (n <= |U| - 9)
static u64 WA[200],WB[200];static bool WAi=false;// inner cells of the two long sides
static bool admis(const St&S,int i){/* windows must be admissible with ALL masks of the king square and of the target while the new masks are added one by one (C3 ii) */if(!WAi){WAi=true;for(int w=0;w<nWM;w++){int x0=8,y0=8,x1=0,y1=0;FOR(z,WM[w]){x0=min(x0,z%8);x1=max(x1,z%8);y0=min(y0,z/8);y1=max(y1,z/8);}if(x1-x0==3){WA[w]=bb(y0*8+x0+1)|bb(y0*8+x0+2);WB[w]=bb(y1*8+x0+1)|bb(y1*8+x0+2);}else{WA[w]=bb((y0+1)*8+x0)|bb((y0+2)*8+x0);WB[w]=bb((y0+1)*8+x1)|bb((y0+2)*8+x1);}}}
  u64 a=WM[i]&(S.kn(0)|S.tm[0]),b=WM[i]&(S.kn(1)|S.tm[1]);if((a&(a-1))||(b&(b-1)))return false;return !((a&WA[i]&&b&WB[i])||(a&WB[i]&&b&WA[i]));}
static inline u64 slide(int k,int s,u64 pass){if(k==3)return KNA[s];u64 d=0;for(int e=(k==2?4:0);e<(k==1?4:8);e++)for(int i=0;i<RL[s][e];i++){u64 b=bb(RY[s][e][i]);if(!(b&pass))break;d|=b;}return d;}
static inline u64 stops(const St&S,const Vis&v,int k,int c){int h=1-c;u64 r=S.pass();if(k==3)return r&~S.kn(h);if(k<2)r&=~v.o[h];if(k==0||k==2)r&=~v.d[h];return r;}
static u64 back(int k,u64 land,u64 R,u64 pass,u64 stop){u64 seen=land,fr=land,hit=0;while(fr){int s=lz(fr);fr&=fr-1;u64 a;if(k==3)a=KNA[s];else{a=0;for(int e=(k==2?4:0);e<(k==1?4:8);e++)for(int i=0;i<RL[s][e];i++){u64 b=bb(RY[s][e][i]);if(b&R)break;a|=b;if(!(b&pass))break;}}hit|=a;u64 n=a&stop&~R&~seen;seen|=n;fr|=n;}return hit;}
static u64 flood(int k,u64 from,u64 pass,u64 stop){u64 seen=from,fr=from;while(fr){int s=lz(fr);fr&=fr-1;u64 d=slide(k,s,pass)&stop&~seen;seen|=d;fr|=d;}return seen;}
static inline u64 NB(const St&S){return (KA[S.K[0]]|KA[S.K[1]])&~S.pw();}
static int FREE_=3;
static bool regrow(St&S){ Vis v=viss(S); u64 kk_=0;FOR(z,S.O&(S.kn(0)|S.kn(1)))if(((S.kn(0)>>z&1)&&(S.id[z]&cls(1,8)))||((S.kn(1)>>z&1)&&(S.id[z]&cls(0,8))))kk_|=bb(z);/* C3 v */u64 M=~(S.BL|S.kk()|S.pw()|v.all|v.end|S.X|kk_|(S.O&(S.kp|NB(S)))),old=S.R; bool f[200],vi[200]={0}; for(int i=0;i<nWM;i++)f[i]=!(WM[i]&~M)&&admis(S,i); bool rm=!old||room(S,1);
  u64 best=0;int bs=-99; for(int i=0;i<nWM;i++)if(f[i]&&!vi[i]){u64 R=0;bool sh=!old;int st[200],n=0;st[n++]=i;vi[i]=1;while(n){int w=st[--n];R|=WM[w];if(!(WM[w]&~old))sh=true;for(int j:LK[w])if(f[j]&&!vi[j])vi[j]=1,st[n++]=j;} if(!rm&&(old&~R))sh=false; int sc=ucells(S,R); if(pc(R)<15)sh=false; if(sh&&sc>bs)bs=sc,best=R;}
  if(!best)return false; u64 lost=old&~best,sw=S.O&best; if(lost){ int n0=min(S.nR,S.nT()); if(n0<=ucells(S,best)-8)lost=0;/* lemma E: all men are brought into the new region, the rest is empty */ S.nR=n0; }
  S.nR=min(pc(best),S.nR+pc(sw&~S.ct)); if(old&~best)S.mv|=old|best;S.ls=(S.ls&~best)|lost;S.O&=~best;S.mb&=~best;S.sl[0]&=~best;S.sl[1]&=~best;S.in&=~best;S.ct&=~best;FOR(z,sw){S.id[z]=0;bkclr(S.bk,z);} S.O|=lost;S.mb|=lost;{u64 dd=dbx(S.pw());FOR(z,lost)S.id[z]=255&~(S.kn(0)>>z&1?cls(1,8):0)&~(S.kn(1)>>z&1?cls(0,8):0)&~(dd>>z&1?0x44:0);} S.R=best; return true;}
static int ABM=0;/* room that is kept free when hidden men are taken in without need */
// hidden men leave for the region, kind by kind
static void absorb(St&S){ Vis v=viss(S); for(bool ch=true;ch;){ ch=false; if(!room(S,1+ABM)&&!(S.ct&&room(S,0)))return; u64 H=S.O&~S.kp&~v.all&~v.end&~NB(S)&~S.BL; if(!H)return; u64 ps=S.pass();
    for(int c=0;c<2;c++)for(int k=0;k<4;k++){ u64 st=stops(S,v,k,c),b=back(k,S.R&st,S.R,ps,st)&H; FOR(z,b)if((S.id[z]>>(4*c+k)&1)&&room(S,S.ct>>z&1?0:1+ABM)){S.id[z]&=~(1<<(4*c+k));S.mb|=bb(z);if(!(S.ct>>z&1))S.nR++,S.ct|=bb(z);S.mv|=S.R;S.mb|=bb(z);if(!S.id[z]){bkclr(S.bk,z);S.O&=~bb(z);S.mb&=~bb(z);S.sl[0]&=~bb(z);S.sl[1]&=~bb(z);S.in&=~bb(z);S.ct&=~bb(z);S.D&=~bb(z);H&=~bb(z);}ch=true;} } } }
static bool settle(St&S){ if(!regrow(S))return false; absorb(S); return safe(S); }
static bool clear(St&S,u64 X){ X&=~S.blk(); if(!(X&S.R)){S.X|=X;return true;} S.X|=X; return settle(S); }
// a man of colour c has gone to t (class km): bishops first where every own man fits; men that may be locked elsewhere (hidden squares) count as used
static inline void bkput(St&S,int c,int t,int km){int l=!(DARK>>t&1),hid=0,hN=0,hO=0;/* own men, own N, own Q R that may be locked on hidden squares */FOR(z,S.O&~(KA[S.K[0]]|KA[S.K[1]])&~S.sl[c]&~S.BL){hid+=(S.id[z]&OWN(c))!=0;hN+=(S.id[z]&cls(c,8))!=0;hO+=(S.id[z]&cls(c,3))!=0;}Bk&B=S.bk;B.in[c]|=bb(t);if(km==8)B.n8[c]++,B.m8[c]|=bb(t);if(km==3||km==2)B.n3[c]++,B.m3[c]|=bb(t);USE.n8[c]=max<int>(USE.n8[c],B.n8[c]+(km==8?hN:0));USE.n3[c]=max<int>(USE.n3[c],B.n3[c]+(km==3||km==2?hO:0));for(int i=0;i<9;i++){if((km&4)&&B.r[c][i][l]>0)B.r[c][i][l]--,B.z[c][i]|=bb(t);else B.q[c][i]++;{int a=min<int>(B.n8[c],2),b=min<int>(B.n3[c],2);QA[c][i][a][b]=max<int>(QA[c][i][a][b],B.q[c][i]+hid);}}}
static inline void bkstart(St&S){memset(&S.bk,0,sizeof S.bk);for(int c=0;c<2;c++)S.bk.in[c]=KA[S.K[c]]&~S.pw()&~S.kk()&S.O;for(int c=0;c<2;c++)for(int i=0;i<9;i++){S.bk.r[c][i][0]=i/3;S.bk.r[c][i][1]=i%3;S.bk.q[c][i]=pc(KA[S.K[c]]&~S.pw()&~S.kk()&S.O);FOR(z,NORMZ[c]&S.O){int l=!(DARK>>z&1);if(S.bk.r[c][i][l]>0)S.bk.r[c][i][l]--,S.bk.z[c][i]|=bb(z),S.bk.q[c][i]--;}}}
static inline void usage(const St&S,int c){ u64 a=(S.sl[c]|KA[S.K[c]])&S.O; int t=pc(a),i=pc(a&S.in&S.sl[c]); NEEDT[c]=max(NEEDT[c],t);NEEDI[c]=max(NEEDI[c],i); }
static long NOROOM=0;static u64 RFQ=0;static bool CLOSING=false;/* closing of a position: men are known to stand on their first squares while nothing has moved; otherwise a man of R can be anywhere on R */
static bool reach1(const St&S,const Vis&v,int t,int c,int k){ u64 ps=S.pass(),st=stops(S,v,k,c);if(!(st>>t&1))return false;u64 po=ps&~S.R;return flood(k,S.R&st,po,st&~S.R)>>t&1;}
// lemma D: an own man of kind in km goes to t (a square of the region is given up first)
static bool put(St&S,int t,int c,int km){ if(--BUDGET<0)return false; if(S.blk()>>t&1)return false; u64 x0=S.X; if(S.R>>t&1){if(!clear(S,bb(t)))return false;if(S.O>>t&1)return false;}
  Vis v=viss(S); if(room(S,1)){for(int k=0;k<4;k++)if(km>>k&1&&!reach1(S,v,t,c,k))return false;S.mv|=S.R;}
  else { // no room: lemma D0 (lem2/l13.cpp) on a linked set Rf of windows without masked cells; the man and an own queen or rook stand on Rf; no condition on n, no shuttle square
    bool f[200],vi[200]={0};u64 mk=S.kn(0)|S.kn(1);bool g=false;u64 RFX=0;for(int i=0;i<nWM;i++)f[i]=!(WM[i]&~S.R)&&!(WM[i]&mk);u64 ps=S.pass(),po=ps&~S.R;for(int i=0;i<nWM&&!g;i++)if(f[i]&&!vi[i]){u64 Rf=0;int st[200],n=0;st[n++]=i;vi[i]=1;while(n){int w=st[--n];Rf|=WM[w];for(int j:LK[w])if(f[j]&&!vi[j])vi[j]=1,st[n++]=j;}
      if(CLOSING){if(S.mv&~Rf)continue;}else if(S.R&~Rf)continue;/* the men asked for must stand on Rf */RFX=Rf;g=true;for(int k=0;k<4&&g;k++)if(km>>k&1){u64 q=stops(S,v,k,c);if(!(q>>t&1)||!(flood(k,Rf&q,po,q&~S.R)>>t&1)||false)g=false;}} if(!g)return false; NOROOM++; RFQ=RFX; S.mv|=RFX; }
  u64 b=bb(t);S.O|=b;S.mb&=~b;S.X=x0&~b;S.id[t]=cls(c,km);S.kp|=b;S.nR--;S.ct&=~b;S.sl[c]|=b;S.sl[1-c]&=~b;if(km&4)S.in&=~b;else S.in|=b;bkput(S,c,t,km);return settle(S);}
static inline void wipe(St&T,int z){bkclr(T.bk,z);u64 b=bb(z);T.ct&=~b;T.D&=~b;T.O&=~b;T.mb&=~b;T.kp&=~b;T.sl[0]&=~b;T.sl[1]&=~b;T.in&=~b;T.id[z]=0;}
static int dirOf(int k,int s){for(int e=0;e<8;e++)if(RL[k][e]&&RY[k][e][0]==s)return e;return -1;}
// z becomes empty: every identity must have a path; region squares behind z on a king line are cleared
static bool rem(St&S,int z){ if(--BUDGET<0)return false; if(!(S.O>>z&1))return true; St T=S; int ids=S.id[z]; bool counted=S.ct>>z&1; wipe(T,z); Vis v=viss(T); u64 V=v.all&~bb(z)&S.R; if(V){if(!clear(S,V))return false;T=S;wipe(T,z);v=viss(T);} if(!safe(T)||!room(T,counted?0:1))return false; u64 ps=T.pass();
  for(int c=0;c<2;c++)for(int k=0;k<4;k++)if(ids>>(4*c+k)&1){u64 st=stops(T,v,k,c);if(!(back(k,T.R&st,T.R,ps,st)>>z&1))return false;}
  if(!counted)T.nR++; T.X|=bb(z);T.mv|=T.R;S=T; return settle(S);}
static bool merge(St&A,const St&B0){ St B=B0; if(A.R!=B.R){ if(!(A.R&~B.R)){swap(A,B);} if(B.R&~A.R)return false; if(!room(A,1))return false; u64 l=A.R&~B.R; A.R=B.R;A.O|=l;A.mb|=l;u64 dd=dbx(A.pw());FOR(z,l)A.id[z]=255&~(A.kn(0)>>z&1?cls(1,8):0)&~(A.kn(1)>>z&1?cls(0,8):0)&~(dd>>z&1?0x44:0); }
  u64 O=A.O|B.O,mb=O&(A.mb|B.mb|(A.O^B.O)); FOR(z,O)A.id[z]=(A.O>>z&1?A.id[z]:0)|(B.O>>z&1?B.id[z]:0); A.O=O;A.mb=mb;A.kp|=B.kp;A.X|=B.X;A.ct=A.ct&B.ct;A.mv|=B.mv|A.R;A.ls|=B.ls;A.em[0]|=B.em[0];A.em[1]|=B.em[1];A.nR=max(A.nR,B.nR);A.in|=B.in;A.sl[0]|=B.sl[0];A.sl[1]|=B.sl[1];for(int c=0;c<2;c++){A.bk.n8[c]=max(A.bk.n8[c],B.bk.n8[c]);A.bk.n3[c]=max(A.bk.n3[c],B.bk.n3[c]);A.bk.m8[c]|=B.bk.m8[c];A.bk.m3[c]|=B.bk.m3[c];A.bk.in[c]|=B.bk.in[c];for(int i=0;i<9;i++){A.bk.q[c][i]=max(A.bk.q[c][i],B.bk.q[c][i]);A.bk.z[c][i]&=B.bk.z[c][i];for(int l=0;l<2;l++)A.bk.r[c][i][l]=min(A.bk.r[c][i][l],B.bk.r[c][i][l]);}}return safe(A);}
static const int CLS[4]={11,8,3,15};
static bool refill(St&S,int c,int y,const vector<int>&kms){for(int km:kms){St T=S;if(put(T,y,c,km)){S=T;return true;}}return false;}
static int ownerOf(const St&S,int z){return KA[S.K[0]]>>z&1?0:KA[S.K[1]]>>z&1?1:-1;}
static bool twoOwners(const St&S,int z){return KA[S.K[0]]&KA[S.K[1]]&bb(z);}// next to both kings: men of either colour can be put there
static bool emptyN(St&S,int y,int depth,u64&sh,int skip=-1);
// one identity on z leaves, with a door if needed: a neighbour x of the king is taken out meanwhile and an own man comes back to x
static bool leave1(St&S,int z,int depth,int skip){ St T=S; if(rem(T,z)){S=T;return true;} if(depth<=0)return false; u64 cand=NB(S)&S.O&(KA[z]|KNA[z])&~bb(z); FOR(x,cand)if(x!=skip){ int ow=ownerOf(S,x); T=S;u64 x0=T.X,sh=0; if(!emptyN(T,x,depth-1,sh,z))continue; if(!rem(T,z))continue; if(!refill(T,ow,x,{15,11,8,3})&&!(twoOwners(T,x)&&refill(T,1-ow,x,{15,11,8,3})))continue; bool g=true;FOR(q,sh)if(!rem(T,q))g=false; if(!g)continue; T.X=x0|bb(z); if(!settle(T))continue; S=T;return true; } return false;}
static bool leaveAll(St&S,int z,int depth,int skip){ St T=S; if(rem(T,z)){S=T;return true;} bool first=!(S.mb>>z&1);St R0=S; if(!first)wipe(R0,z); bool f=first; for(int i=0;i<8;i++)if(S.id[z]>>i&1){ T=S;T.id[z]=1<<i;T.mb&=~bb(z); if(!leave1(T,z,depth,skip))return false; if(f)R0=T,f=false;else if(!merge(R0,T))return false; } if(R0.O>>z&1)return false; S=R0; S.X|=bb(z); return settle(S);}
// neighbour y of a king becomes empty.  sh: shields that were put behind it
static bool emptyN(St&S,int y,int depth,u64&sh,int skip){ sh=0; if(!(S.O>>y&1))return true; St T=S; if(leaveAll(T,y,depth,skip)){S=T;return true;} int c=ownerOf(S,y); if(c<0)return false; int k=S.K[c],e=dirOf(k,y); for(int j=1;j<RL[k][e]&&j<5;j++){int q=RY[k][e][j];if(S.blk()>>q&1)break;for(int km:CLS){T=S;if(!put(T,q,c,km))continue;if(leaveAll(T,y,depth,skip)){S=T;sh=bb(q);return true;}break;}} return false;}
static int DEPTH=1;
static bool exchange(St&S,int c,int z,int bad,const vector<int>&kms={15,11,8,3}){ bad&=S.id[z]; if(!(S.O>>z&1)||!bad)return true; int good=S.id[z]&~bad; bool me=S.mb>>z&1; u64 x0=S.X;
  for(int km:kms){ St R0=S; bool f=true; if(good){R0.id[z]=good;f=false;} else if(me){wipe(R0,z);f=false;} bool ok=true; for(int i=0;i<8&&ok;i++)if(bad>>i&1){ St T=S;T.id[z]=1<<i;T.mb&=~bb(z);u64 sh; ok=false; if(!emptyN(T,z,DEPTH,sh))break; if(!put(T,z,c,km))break; bool g=true;FOR(q,sh)if(!rem(T,q))g=false; if(!g)break; T.X=x0;if(!settle(T))break; if(f)R0=T,f=false;else if(!merge(R0,T))break; ok=true; }
    if(ok&&settle(R0)){S=R0;return true;} } return false;}
// identities tau leave the hidden square z
static bool evict(St&S,int z,int tau){ tau&=S.id[z]; if(!(S.O>>z&1)||!tau)return true; St R0=S;R0.id[z]&=~tau;if(!R0.id[z])wipe(R0,z);else R0.mb|=bb(z); for(int i=0;i<8;i++)if(tau>>i&1){St T=S;T.id[z]=1<<i;T.mb&=~bb(z);u64 x0=T.X;if(!leave1(T,z,DEPTH,-1))return false;T.X=x0;if(!merge(R0,T))return false;} S=R0;return settle(S);}
static bool attackedByPawn(const St&S,int c,int t){FOR(z,S.P[1-c])if(PAT[1-c][z]>>t&1)return true;return false;}
static int ORDER=0;/* order in which the ways are tried */static int NODES,WD; static string WHY; static void why(int d,const string&w,const St&S){if(d>WD){WD=d;WHY=w+"\n"+show(S);}}
static bool prep(St S,int c,int t,St&out,int depth){ if(--NODES<0||BUDGET<0)return false; int k=S.K[c]; u64 kp=S.pw()|bb(S.K[1-c]);
  if(S.O>>t&1){ int e=dirOf(k,t); vector<St> cand; {St T=S;if(leaveAll(T,t,DEPTH,-1))cand.push_back(T);} for(int j=1;j<RL[k][e]&&j<4;j++){int q=RY[k][e][j];if(S.blk()>>q&1)break;for(int km:{15,11,8,3}){St T=S;if(put(T,q,c,km)){if(leaveAll(T,t,DEPTH,-1))cand.push_back(T);break;}}}
    if(cand.empty()){St T=S;if(exchange(T,c,t,255&~cls(c,8),{8})&&rem(T,t))cand.push_back(T);}
    if(ORDER==1)reverse(cand.begin(),cand.end());if(ORDER==2)stable_sort(cand.begin(),cand.end(),[&](const St&x,const St&y){return x.bk.q[c][4]<y.bk.q[c][4];});for(auto&T:cand)if(clear(T,bb(t))&&prep(T,c,t,out,depth+1))return true; why(depth,"t",S);return false; }
  if(!clear(S,bb(t))||(S.O>>t&1)){why(depth,"t clear",S);return false;}
  int e0=dirOf(t,k); if(S.tm[c]!=KNA[t]){S.tm[c]=KNA[t];if(!settle(S)){why(depth,"windows for all masks",S);return false;}return prep(S,c,t,out,depth+1);}
  u64 NT=KNA[t]&~(kp|bb(k)); for(u64 left=NT&~S.kn(c);left;){ /* lemma M, one cell after the other; cells outside the region first */ bool pr=false; FOR(z,left){ if(!(S.R>>z&1)){S.em[c]|=bb(z);left&=~bb(z);pr=true;continue;} St Q=S;u64 x0=Q.X;if(!clear(Q,bb(z))||((Q.O|Q.R)>>z&1))continue;Q.em[c]|=bb(z);Q.X=x0;if(!settle(Q))continue;S=Q;left&=~bb(z);pr=true; } if(!pr){why(depth,"N* cells",S);return false;} }
  FOR(z,S.O&KNA[t])if(S.id[z]&cls(1-c,8)){ int ow=ownerOf(S,z); bool g=ow<0?evict(S,z,cls(1-c,8)):exchange(S,ow,z,cls(1-c,8)); if(!g&&twoOwners(S,z))g=exchange(S,1-ow,z,cls(1-c,8));if(!g){why(depth,"knight square "+nm(z),S);return false;} return prep(S,c,t,out,depth+1); }
  for(int e=0;e<8;e++)if(e!=e0&&RL[t][e]){ u64 ray=0;int f=-1; for(int j=0;j<RL[t][e];j++){int q=RY[t][e][j];if(kp>>q&1||q==k)break;if(S.O>>q&1){if(S.id[q]&ATT(c,e<4)){f=q;break;}if(!(S.mb>>q&1))break;continue;}if(S.R>>q&1)ray|=bb(q);}
    if(!ray&&f<0)continue; vector<St> cand; int first=RY[t][e][0];
    if(!(S.O>>first&1)){ for(int j=0;j<RL[t][e]&&j<3;j++){int q=RY[t][e][j];if((S.O|kp)>>q&1)break;bool g=false;for(int km:{15,11,8,3}){St T=S;if(put(T,q,c,km)){cand.push_back(T);g=true;break;}}if(g)break;} }
    if(f>=0){ St T=S; int ow=ownerOf(S,f); if(twoOwners(S,f)){if(exchange(T,c,f,ATT(c,e<4)))cand.push_back(T);T=S;if(exchange(T,1-c,f,ATT(c,e<4),{e<4?8:10,8}))cand.push_back(T);}else if(ow==c){if(exchange(T,ow,f,ATT(c,e<4)))cand.push_back(T);} else if(ow==1-c){if(exchange(T,ow,f,ATT(c,e<4),{e<4?8:10,8}))cand.push_back(T);} else if(evict(T,f,ATT(c,e<4)))cand.push_back(T); }
    if(ray){St T=S;if(clear(T,ray))cand.push_back(T);}
    if(ORDER==1)reverse(cand.begin(),cand.end());if(ORDER==2)stable_sort(cand.begin(),cand.end(),[&](const St&x,const St&y){return x.bk.q[c][4]<y.bk.q[c][4];});for(auto&T:cand)if(prep(T,c,t,out,depth+1))return true; why(depth,"line "+to_string(e)+(f>=0?nm(f):""),S);return false; }
  out=S; return true; }
static bool isnode(const St&S){u64 n=NB(S);return !(n&~S.cert()&~CORN)&&!(S.O&S.kp&~n);}
static bool tidy(St&S){ for(int it=0;it<30;it++){ bool ch=false; S.X=0;S.kp&=NB(S); if(!settle(S))return false; u64 n=NB(S);
    FOR(z,S.O&~n&(viss(S).all|viss(S).end)){if(S.O>>z&1){St T=S;if(leaveAll(T,z,0,-1)){S=T;S.X=0;ch=true;}}}
    int bs=-999;St B; for(int i=0;i<2;i++)FOR(z,KA[S.K[i]]&~S.pw()&~S.cert()&~CORN){ if(S.O>>z&1){/* perhaps empty: if empty, fill */ for(int km:{15,11,8,3}){St T=S,V=S;wipe(T,z);if(put(T,z,i,km)){V.mb&=~bb(z);if(merge(V,T)&&settle(V)&&(V.cert()>>z&1)){S=V;ch=true;}break;}} continue;}
      for(int km:{15,11,8,3}){St T=S;if(put(T,z,i,km)){int sc=pc(T.R)-pc(T.O)+(km==15?3:km==11?1:0);if(sc>bs)bs=sc,B=T;break;}}}
    if(bs>-999){S=B;ch=true;} S.kp&=NB(S); if(isnode(S))return true; if(!ch)return false; } return false; }
static bool closed(St&S,int a,int b,u64 pw,u64 pb){ memset(&S,0,sizeof S); S.em[0]=S.em[1]=0; T0=26-pc(pw|pb); S.K[0]=a;S.K[1]=b;S.P[0]=pw;S.P[1]=pb; if(dist(a,b)<2||((pw|pb)&(bb(a)|bb(b)))||!pawnok(S))return false;
  S.O=~(S.kk()|S.pw()); S.mb=S.O&~(NB(S)&~CORN); FOR(z,S.O){S.id[z]=255;for(int i=0;i<2;i++){if(KA[S.K[i]]>>z&1)S.id[z]&=~ATT(i,dirOf(S.K[i],z)<4);if(KNA[S.K[i]]>>z&1)S.id[z]&=~cls(1-i,8);}if(dbx(S.pw())>>z&1)S.id[z]&=~0x44;if(!S.id[z])return false;}
  S.kp=NB(S); bkstart(S); S.nR=99; if(!regrow(S))return false; S.nR=99; if(!room(S,1))return false; absorb(S); return safe(S);}
static bool kingstep(const St&S0,int c,int t,St&out,int nodes=60,long bud=4000){ int o=S0.K[1-c]; if(dist(t,o)<2||S0.pw()>>t&1||attackedByPawn(S0,c,t))return false; NODES=nodes;BUDGET=bud;WD=-1; St T; if(!prep(S0,c,t,T,0)){WHY="prep: "+WHY;return false;}
  T.K[c]=t;T.em[c]=0;T.tm[c]=0; if(!safe(T)){WHY="unsafe after step\n"+show(T);return false;} T.X=0; BUDGET+=500; if(!tidy(T)){WHY="tidy\n"+show(T);return false;} out=T;return true;}
// hidden men leave through doors: a neighbour of a king is taken out meanwhile
static int purge(St&S,long bud=20000){ int n=0; for(bool ch=true;ch;){ch=false; FOR(z,S.O&~S.cert()&~NB(S)){ if(!(S.O>>z&1))continue; for(int i=0;i<8;i++)if((S.O>>z&1)&&(S.id[z]>>i&1)){St T=S;BUDGET=bud/10;if(evict(T,z,1<<i)&&T.R==S.R&&!(T.O&~S.O)){T.kp&=NB(T);T.X=0;S=T;ch=true;n++;}}} if(ch){S.kp&=NB(S);S.X=0;settle(S);}} return n;}
// pawn of colour c goes back from x to y (one square)
static bool pawnback(const St&S0,int c,int x,St&out,long bud=4000){ int y=x+(c?8:-8); if(y<8||y>55||((S0.pw()|S0.kk())>>y&1))return false; if(PAT[c][y]&bb(S0.K[1-c]))return false; St S=S0; BUDGET=bud; u64 sh=0; vector<St> cand; 
  if(S.O>>y&1){ St T=S; if(ownerOf(S,y)>=0){ if(emptyN(T,y,DEPTH,sh))cand.push_back(T); } else if(leaveAll(T,y,DEPTH,-1))cand.push_back(T); if(ownerOf(S,y)>=0){T=S;if(exchange(T,ownerOf(S,y),y,255&~cls(ownerOf(S,y),8),{8})&&rem(T,y))cand.push_back(T);} if(cand.empty())return false; } else cand.push_back(S);
  u64 nd=dbx((S0.pw()&~bb(x))|bb(y))&~dbx(S0.pw());
  for(auto T:cand){ if(nd){bool g=true;FOR(z,nd&~T.kk()&~T.pw()){if(T.R>>z&1){if(!clear(T,bb(z))){g=false;break;}}if((T.O>>z&1)&&(T.id[z]&0x44)){int ow=ownerOf(T,z);bool e=ow>=0?exchange(T,ow,z,0x44,{11,8,3}):evict(T,z,0x44);if(!e||((T.O>>z&1)&&(T.id[z]&0x44))||(T.R>>z&1)){g=false;break;}}}if(!g)continue;}
    if(!clear(T,bb(y))||(T.O>>y&1))continue; St V=T;V.P[c]=(V.P[c]&~bb(x))|bb(y); u64 X=viss(V).all&T.R; if(X&&!clear(T,X))continue; V=T;V.P[c]=(V.P[c]&~bb(x))|bb(y);V.X=0;{u64 dd=dbx(V.pw());bool g=true;FOR(z,dd&V.O)if(V.id[z]&0x44)g=false;if(dd&V.R)g=false;if(!g)continue;} if(!safe(V))continue; BUDGET+=500; if(!tidy(V))continue; out=V;return true; } return false;}
