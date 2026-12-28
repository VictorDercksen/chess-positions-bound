// Referee's engine for controlled states with one pawn. Written from the text of tracks/v3/REPORT.md before reading the author's engine.
// squares a1=0..h8=63; kinds bit0 Q, bit1 R, bit2 B, bit3 N; colours 0 white 1 black
#pragma once
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;typedef unsigned char u8;
#define BB(s) (1ull<<(s))
static inline int pop(u64 x){return __builtin_popcountll(x);}static inline int low(u64 x){return __builtin_ctzll(x);}
#define FOR(s,x) for(u64 _b##s=(x),s;_b##s&&(s=low(_b##s),true);_b##s&=_b##s-1)
static u64 NA[64],KG[64];static int RY[64][8][8],RN[64][8];static const u64 CO=0x8100000000000081ull,DARK=0xAA55AA55AA55AA55ull;
static vector<u64> WI;static vector<vector<int>> WL;static int NOFF=25;/* officers */
static void init(){int dx[8]={1,-1,0,0,1,1,-1,-1},dy[8]={0,0,1,-1,1,-1,1,-1};for(int s=0;s<64;s++){int x=s&7,y=s>>3;NA[s]=KG[s]=0;for(int t=0;t<64;t++){int a=abs((t&7)-x),b=abs((t>>3)-y);if(a*b==2)NA[s]|=BB(t);if(max(a,b)==1)KG[s]|=BB(t);}for(int d=0;d<8;d++){int n=0,a=x+dx[d],b=y+dy[d];while(a>=0&&a<8&&b>=0&&b<8){RY[s][d][n++]=b*8+a;a+=dx[d];b+=dy[d];}RN[s][d]=n;}}
 for(int o=0;o<2;o++){int w=o?3:4,h=o?4:3;for(int y=0;y+h<=8;y++)for(int x=0;x+w<=8;x++){u64 m=0;for(int i=0;i<w;i++)for(int j=0;j<h;j++)m|=BB((y+j)*8+x+i);WI.push_back(m);}}WL.resize(WI.size());for(size_t i=0;i<WI.size();i++)for(size_t j=0;j<WI.size();j++)if(i!=j&&pop(WI[i]&WI[j])==9)WL[i].push_back(j);}
static inline int cheb(int a,int b){return max(abs((a&7)-(b&7)),abs((a>>3)-(b>>3)));}
static inline bool la(int d,int k){return d<4?k<2:(k==0||k==2);}
struct S{int K[2];int P=-1,pc=0;u64 F=0,U=0,R=0;u8 m[64][2];u8 tag[64];/* tag: 0 man already there at the start, 15/11/8/3 type of the slot */
 u64 pw()const{return P<0?0:BB(P);}u64 blk()const{return F|BB(K[0])|BB(K[1])|pw();}u64 emp()const{return ~(blk()|U|R);}int n()const{return NOFF-pop(F);}};
static u64 pawnAtt(int p,int c){if(p<0)return 0;u64 r=0;int x=p&7,y=p>>3,yy=c?y-1:y+1;if(yy<0||yy>7)return 0;if(x)r|=BB(yy*8+x-1);if(x<7)r|=BB(yy*8+x+1);return r;}
static u64 vis1(const S&s,int i){u64 v=0,b=s.blk();for(int d=0;d<8;d++)for(int j=0;j<RN[s.K[i]][d];j++){int q=RY[s.K[i]][d][j];if(b>>q&1)break;v|=BB(q);}return v;}
static u64 vis(const S&s){return vis1(s,0)|vis1(s,1);}
static u64 hit(const S&s,int c,int k){int q0=s.K[1-c];if(k==3)return NA[q0];u64 a=0,b=s.blk();for(int d=0;d<8;d++)if(la(d,k))for(int j=0;j<RN[q0][d];j++){int q=RY[q0][d][j];if(b>>q&1)break;a|=BB(q);}return a;}
// invariant
static bool safe(const S&s){if(KG[s.K[0]]>>s.K[1]&1)return false;if(pawnAtt(s.P,s.pc)>>s.K[1-s.pc]&1)return false;u64 b=s.blk();for(int i=0;i<2;i++){if(NA[s.K[i]]&s.R)return false;for(int d=0;d<8;d++)for(int j=0;j<RN[s.K[i]][d];j++){int q=RY[s.K[i]][d][j];if(b>>q&1){if(s.F>>q&1)for(int k=0;k<4;k++)if((s.m[q][1-i]>>k&1)&&la(d,k))return false;break;}if((s.U|s.R)>>q&1)return false;}
  FOR(q,NA[s.K[i]]&s.F)if(s.m[q][1-i]>>3&1)return false;}return true;}
static void comps(u64 ok,vector<u64>&out,vector<vector<int>>*ws=0){int n=WI.size();static thread_local vector<char> f,se;f.assign(n,0);se.assign(n,0);for(int i=0;i<n;i++)f[i]=!(WI[i]&~ok);out.clear();if(ws)ws->clear();vector<int> q;for(int i=0;i<n;i++)if(f[i]&&!se[i]){q.assign(1,i);se[i]=1;u64 r=0;for(size_t h=0;h<q.size();h++){r|=WI[q[h]];for(int j:WL[q[h]])if(f[j]&&!se[j]){se[j]=1;q.push_back(j);}}out.push_back(r);if(ws)ws->push_back(q);}}
static u64 freeSq(const S&s){return ~(s.blk()|vis(s)|NA[s.K[0]]|NA[s.K[1]]);}
// enlarge R to its whole component of free windows
static bool grow(S&s){vector<u64> c;vector<vector<int>> w;comps(freeSq(s),c,&w);for(size_t i=0;i<c.size();i++)if(!(s.R&~c[i])){bool sh=false;for(int j:w[i])if(!(WI[j]&~s.R))sh=true;if(sh){s.R=c[i];s.U&=~c[i];return true;}}return false;}
// B+ with D empty: R shrinks, the squares given up are empty afterwards
static bool shrink(S&s,u64 X){if(!(s.R&X))return true;vector<u64> c;comps(s.R&~X,c);u64 b=0;for(u64 r:c)if(pop(r)>pop(b))b=r;if(pop(b)-8<s.n())return false;s.R=b;return true;}
static void one(const S&s,int k,int z,u64 E,u64&stop,u64&reg){stop=reg=0;if(k==3){stop=NA[z]&E;reg=NA[z]&s.R;return;}for(int d=0;d<8;d++)if(la(d,k))for(int j=0;j<RN[z][d];j++){int q=RY[z][d][j];if(s.R>>q&1){reg|=BB(q);break;}if(!(E>>q&1))break;stop|=BB(q);}}
static bool enters(const S&s,int z,int c,int k){u64 E=s.emp()&~BB(z),bad=hit(s,c,k),seen=BB(z),fr=seen;while(fr){int q=low(fr);fr&=fr-1;u64 st,rg;one(s,k,q,E,st,rg);if(rg)return true;st&=~bad&~seen;seen|=st;fr|=st;}return false;}
static bool reach(const S&s,int c,int k,int t){u64 E=s.emp(),bad=hit(s,c,k);if(bad>>t&1)return false;// backwards from t
 u64 seen=BB(t),fr=seen;while(fr){int q=low(fr);fr&=fr-1;u64 st,rg;one(s,k,q,E&~BB(t),st,rg);if(rg)return true;st&=~bad&~seen;seen|=st;fr|=st;}return false;}
static bool fitk(int k,int t,int zc){(void)t;(void)zc;(void)k;return true;}
static bool sendk(const S&s,int c,int k,int t){if(!reach(s,c,k,t))return false;u64 st,rg;one(s,k,t,s.emp(),st,rg);return (st&~hit(s,c,k)&~BB(t))!=0;}
static bool sendg(const S&s,int c,int k,int t){if(sendk(s,c,k,t))return true;// give up one region square as shuttle square
 S z=s;u64 st,rg;z.R=0;one(z,k,t,s.emp()|s.R,st,rg);FOR(p,st&s.R&~hit(s,c,k)){S v=s;if(!shrink(v,BB(p))||(v.R>>p&1))continue;if(sendk(v,c,k,t))return true;}return false;}
static void clearU(S&s){if(s.n()>pop(s.R)-8)return;for(bool ch=true;ch;){ch=false;FOR(z,s.U){bool ok=true;for(int c=0;c<2&&ok;c++)for(int k=0;k<4&&ok;k++){if(k==3&&(NA[s.K[1-c]]>>z&1))continue;ok=enters(s,z,c,k);}if(ok){s.U&=~BB(z);ch=true;}}}}
// accounting hook: called after every change of F
struct Acc{int need[2][3][3];int n8[2],n3[2];void clr(){memset(this,0,sizeof *this);}
 void see(const S&){}
 // called when a man of colour c has been sent (he is included); slots filled at the start of the step count as Q, R, N
 void sent(const S&s,int c){{int st=0,o=0,d=0,l=0,e=0,t=0;FOR(q,s.F){if(!s.m[q][c]||s.m[q][1-c])continue;switch(s.tag[q]){case 0:st++;break;case 11:o++;break;case 15:(DARK>>q&1?d:l)++;break;case 8:e++;break;default:t++;}}for(int i=0;i<3;i++)for(int j=0;j<3;j++)need[c][i][j]=max(need[c][i][j],st+o+max(0,d-i-1)+max(0,l-j-1));n8[c]=max(n8[c],e);n3[c]=max(n3[c],t);}}
 void add(const Acc&b){for(int c=0;c<2;c++){for(int i=0;i<3;i++)for(int j=0;j<3;j++)need[c][i][j]=max(need[c][i][j],b.need[c][i][j]);n8[c]=max(n8[c],b.n8[c]);n3[c]=max(n3[c],b.n3[c]);}}};
struct T{S s;Acc a;};
static const char*why="";
static bool fin(T&t){if(!grow(t.s)){why="grow";return false;}clearU(t.s);if(!safe(t.s)){why="safe";return false;}return true;}
// put an own man of colour c, any kind of km, on z
static bool put(T&t0,int c,int km,int z){T t=t0;S&s=t.s;if((s.blk()|s.U)>>z&1)return false;if(s.R>>z&1){if(!shrink(s,BB(z)))return false;}for(int k=0;k<4;k++)if((km>>k&1)&&!sendg(s,c,k,z))return false;s.F|=BB(z);s.m[z][c]=km;s.m[z][1-c]=0;s.tag[z]=km==15?15:km==11?11:km==8?8:3;if(!fin(t))return false;t.a.sent(s,c);t0=t;return true;}
static bool putAny(T&t,int c,int z){return put(t,c,15,z)||put(t,c,11,z);}
static bool endFix(T&t0,int c,int z,int depth);
// take the man on z (frozen) into R
static bool absorb(T&t0,int z,int depth=0){T t=t0;S&s=t.s;if(!(s.F>>z&1))return false;S o=s;o.F&=~BB(z);u64 v=vis(o)&~BB(z);if(v&s.U)return false;if(!shrink(s,v&s.R))return false;o=s;o.F&=~BB(z);if(o.n()>pop(o.R)-8)return false;
 if(!safe(o)){if(depth)return false;for(int c=0;c<2;c++){T f=t0;if(endFix(f,c,z,1)&&absorb(f,z,1)){t0=f;return true;}}return false;}
 for(int c=0;c<2;c++)for(int k=0;k<4;k++)if((s.m[z][c]>>k&1)&&!enters(o,z,c,k))return false;s.F&=~BB(z);if(!fin(t))return false;t0=t;return true;}
static int dirOf(int k,int z){for(int d=0;d<8;d++)for(int j=0;j<RN[k][d];j++)if(RY[k][d][j]==z)return d;return -1;}
// exchange neighbour z of king c for an own man with kinds km
static bool exch(T&t0,int c,int z,int km,int depth=0){if(((t0.s.m[z][c]&~km)==0)&&!t0.s.m[z][1-c])return true;
 for(int r=0;r<2;r++){{T t=t0;if(absorb(t,z,depth)&&put(t,c,km,z)){t0=t;return true;}}
 int d=dirOf(t0.s.K[c],z);if(d<0)return false;u64 b=t0.s.blk();int j=0;while(RY[t0.s.K[c]][d][j]!=z)j++;
 for(j++;j<RN[t0.s.K[c]][d];j++){int q=RY[t0.s.K[c]][d][j];if(b>>q&1)break;for(int sh:{11,8,3}){T t=t0;if(!put(t,c,sh,q))continue;T t1=t;if(!absorb(t1,z,depth))continue;T t2=t1;if(put(t2,c,km,z)&&absorb(t2,q,depth)){t0=t2;return true;}
   if(!(sh&~km)){// shield steps back to z
    bool g=true;S y=t1.s;y.F&=~BB(q);for(int k=0;k<4&&g;k++)if(sh>>k&1){u64 E=y.emp()&~BB(q),bad=hit(y,c,k),seen=BB(q),fr=seen;while(fr){int a=low(fr);fr&=fr-1;u64 st,rg;one(y,k,a,E,st,rg);st&=~bad&~seen;seen|=st;fr|=st;}if(!(seen>>z&1))g=false;}
    if(g&&safe(y)){T t3=t1;t3.s=y;t3.s.F|=BB(z);t3.s.m[z][c]=sh;t3.s.m[z][1-c]=0;t3.s.tag[z]=t1.s.tag[q];if(fin(t3)){t0=t3;return true;}}}}}
  if(r||depth)break;T f=t0;if(!endFix(f,c,z,1))break;t0=f;}
 return false;}
static int useHelp=1,endHelp=0;static bool exchH(T&t0,int c,int z,int km);
static bool putNb(T&t,int c,int z){if(!(NA[t.s.K[1-c]]>>z&1))return put(t,c,15,z)||put(t,c,11,z)||put(t,c,8,z)||put(t,c,3,z);return put(t,c,7,z)||put(t,c,3,z);}
// exchange with the help of one more own neighbour of the same king, taken out for the moment
static bool exchH1(T&t0,int c,int z,int km){if(exch(t0,c,z,km))return true;if(!useHelp)return false;
 FOR(w,KG[t0.s.K[c]]&t0.s.F){if(w==z)continue;{T t=t0;if((absorb(t,w)||(exch(t,c,w,8)&&absorb(t,w)))&&exch(t,c,z,km)&&putNb(t,c,w)){t0=t;return true;}}
  int d=dirOf(t0.s.K[c],w);u64 b=t0.s.blk();for(int j=1;j<RN[t0.s.K[c]][d];j++){int q=RY[t0.s.K[c]][d][j];if(b>>q&1)break;for(int sh:{11,8}){T t=t0;if(put(t,c,sh,q)&&(absorb(t,w)||(exch(t,c,w,8)&&absorb(t,w)))&&exch(t,c,z,km)&&putNb(t,c,w)&&absorb(t,q)){t0=t;return true;}}}}
 return false;}
static bool merge(T&a,const T&b){if(a.s.F!=b.s.F||a.s.R!=b.s.R||a.s.U!=b.s.U)return false;FOR(q,a.s.F){a.s.m[q][0]|=b.s.m[q][0];a.s.m[q][1]|=b.s.m[q][1];if(a.s.tag[q]!=b.s.tag[q])a.s.tag[q]=a.s.tag[q]&&b.s.tag[q]?min(a.s.tag[q],b.s.tag[q]):0;}a.a.add(b.a);a.a.see(a.s);return true;}
// the kind of the man on z is known to the players: one way for every kind
static bool exchH(T&t0,int c,int z,int km){if(exchH1(t0,c,z,km))return true;if(!useHelp||pop(t0.s.m[z][0])+pop(t0.s.m[z][1])<2)return false;T o;bool first=true;
 for(int cc=0;cc<2;cc++)for(int k=0;k<4;k++)if(t0.s.m[z][cc]>>k&1){T t=t0;t.s.m[z][cc]=1<<k;t.s.m[z][1-cc]=0;if(!exchH1(t,c,z,km))return false;if((t.s.m[z][c]&~km)||t.s.m[z][1-c])return false;if(first){o=t;first=false;}else if(!merge(o,t))return false;}t0=o;return true;}
// a man who is not needed (any kind, any colour) goes to a hidden square outside R for the moment
static bool park(T&t0,int z){T t=t0;S&s=t.s;if((s.R>>z&1)&&!shrink(s,BB(z)))return false;if(!((s.emp()&~s.R)>>z&1)||((vis(s)|NA[s.K[0]]|NA[s.K[1]]|KG[s.K[0]]|KG[s.K[1]])>>z&1))return false;for(int c=0;c<2;c++)for(int k=0;k<4;k++)if(!sendg(s,c,k,z))return false;s.F|=BB(z);s.m[z][0]=s.m[z][1]=15;s.tag[z]=99;if(!fin(t))return false;t0=t;return true;}
static int usePark=1;static long nPark=0;static int maxPark=0;
static bool exchP(T&t0,int c,int z,int km){if(exchH(t0,c,z,km))return true;if(!usePark)return false;
 // squares needed: the line behind z up to a possible shield, or the line behind another neighbour w; fill squares that would be cut off
 S&s=t0.s;static mt19937 rg(5);vector<u64> Xs;u64 b=s.blk();FOR(w,KG[s.K[c]]&s.F){if(0)continue;int d=dirOf(s.K[c],w);u64 l=0;for(int j=1;j<RN[s.K[c]][d];j++){int q=RY[s.K[c]][d][j];if(b>>q&1)break;l|=BB(q);if(count(Xs.begin(),Xs.end(),BB(q))==0)Xs.push_back(BB(q));if(l!=BB(q))Xs.push_back(l);}}
 for(u64 X:Xs){if(!(X&s.R))X=0;vector<u64> cc;comps(s.R&~X,cc);sort(cc.begin(),cc.end(),[](u64 x,u64 y){return pop(x)>pop(y);});for(size_t h=0;h<cc.size()&&h<2;h++){u64 r=cc[h];if(pop(r)<16)break;int need=s.n()+8-pop(r);for(int ex=0;ex<=2;ex++){int k=need+ex;if(k<=0||k>7)continue;for(int tr=0;tr<3;tr++){vector<int> cand;FOR(q,~(X|r|b)&~vis(s))cand.push_back(q);if(tr==0)sort(cand.begin(),cand.end(),[&](int x,int y){return cheb(x,z)>cheb(y,z);});else shuffle(cand.begin(),cand.end(),rg);T t=t0;vector<int> pk;for(int q:cand){if((int)pk.size()==k)break;T u=t;if(park(u,q)){t=u;pk.push_back(q);}}if((int)pk.size()<k)continue;T u=t;if(!exchH(u,c,z,km))continue;reverse(pk.begin(),pk.end());bool g=true;while(!pk.empty()&&g){g=false;for(size_t i=0;i<pk.size();i++)if(absorb(u,pk[i])){pk.erase(pk.begin()+i);g=true;break;}}if(!pk.empty())continue;nPark++;maxPark=max(maxPark,k);t0=u;return true;}}}}
 return false;}
// a neighbour leaves for good, if needed after an exchange for a kind that can go
static bool absorbH(T&t0,int z){if(absorb(t0,z))return true;for(int c=0;c<2;c++)if(KG[t0.s.K[c]]>>z&1)for(int km:{8,4,2,1,3}){if(km==4&&0)continue;T t=t0;if(exchH(t,c,z,km)&&absorb(t,z)){t0=t;return true;}}return false;}
// the first man behind z on the line of king c could attack: exchange him (a neighbour of the other king) for a harmless kind
static bool endFix(T&t0,int c,int z,int depth){S&s=t0.s;int d=dirOf(s.K[c],z);if(d<0)return false;u64 b=s.blk()&~BB(z);for(int j=0;j<RN[s.K[c]][d];j++){int q=RY[s.K[c]][d][j];if(b>>q&1){if(!(s.F>>q&1))return false;bool bad=false;for(int k=0;k<4;k++)if((s.m[q][1-c]>>k&1)&&la(d,k))bad=true;if(!bad||!(KG[s.K[1-c]]>>q&1))return false;for(int km:{8,d<4?4:2}){if(km==8&&(NA[s.K[c]]>>q&1))continue;{T t=t0;if(exch(t,1-c,q,km,depth)){t0=t;return true;}}static int lev=0;if(endHelp&&!lev){T t=t0;lev++;bool g=exchH(t,1-c,q,km);lev--;if(g){t0=t;return true;}}}return false;}}return false;}
static void trim(S&s);
static bool nodeState(int a,int b,int P,int pc,S&s,bool unk=false){s=S();memset(s.m,0,sizeof s.m);memset(s.tag,0,sizeof s.tag);s.K[0]=a;s.K[1]=b;s.P=P;s.pc=pc;if(P==a||P==b||a==b)return false;if(cheb(a,b)<3)return false;for(int i=0;i<2;i++)FOR(q,KG[s.K[i]]&~CO&~s.pw()){s.F|=BB(q);s.m[q][i]=15;if(unk){int d=dirOf(s.K[i],q);s.m[q][1-i]=d<4?12:10;if(NA[s.K[1-i]]>>q&1)s.m[q][i]&=7;}}
 u64 v=vis(s);vector<u64> c;comps(freeSq(s),c);u64 r=0;for(u64 x:c)if(pop(x)>pop(r))r=x;if(!r)return false;s.R=r;s.U=~(s.blk()|r|v);trim(s);if(s.n()>pop(r)-8)return false;clearU(s);return safe(s);}
// own neighbours of one king may stand at knight's distance of the other: then he is no knight
static void trim(S&s){for(int i=0;i<2;i++)FOR(q,KG[s.K[i]]&s.F){if(!s.m[q][i])continue;if(NA[s.K[1-i]]>>q&1)s.m[q][i]&=7;}}
static string sq(int s){return s<0?"-":string(1,'a'+(s&7))+char('1'+(s>>3));}
static string pic(const S&s){string r;for(int y=7;y>=0;y--){for(int x=0;x<8;x++){int q=y*8+x;r+=q==s.K[0]?'K':q==s.K[1]?'k':q==s.P?(s.pc?'p':'P'):s.F>>q&1?(s.m[q][0]&&s.m[q][1]?'?':s.m[q][0]?'w':'b'):s.U>>q&1?'u':s.R>>q&1?'.':'_';}r+='\n';}return r;}
