#pragma once
// RL: region lemma. see REPORT.md
// Compaction lemma on a rectangle W x H (no obstacles, outside = blocked).  Windows 4x3/3x4 inside, families from gc6b.txt (a,b<=4,total<=6).
// Checks that every placement of at most amax men (at most 4 bishops per square colour) is connected, inside the rectangle, to one where the
// men stand on the first squares of a fixed parking order.
#include <bits/stdc++.h>
using namespace std;static int best;typedef uint64_t u64;typedef unsigned __int128 u128;
#ifndef BCAP
#define BCAP 4
#endif
static const int BC=BCAP;
static vector<array<int,3>> TR;static int TI[6][6][8];static u128 fam[2][4096];
static unsigned wrefl(unsigned m,int h,int w){unsigned r=0;for(int s=0;s<12;s++)if(m>>s&1){int x=s%4,y=s/4;if(h)x=3-x;if(w)y=2-y;r|=1u<<(y*4+x);}return r;}
static int pc(u64 x){return __builtin_popcountll(x);}static const u64 DK=0xAA55AA55AA55AA55ull;
struct Win{int rot,x0,y0;u64 mask;int sq[12];int par;};
static vector<Win> WN;static int CD=BCAP,CL=BCAP; // current bounds for the number of dark/light bishops in the region
static vector<vector<int>> NB;
static void load(const char*fn){memset(TI,-1,sizeof TI);for(int n=0;n<=6;n++)for(int a=0;a<=BC&&a<=n;a++)for(int b=0;b<=BC&&a+b<=n;b++){TI[a][b][n-a-b]=TR.size();TR.push_back({a,b,n-a-b});}
  ifstream f(fn);string l;while(getline(f,l)){istringstream is(l);unsigned m,z;is>>m>>z;if(z)continue;u128 t=1,u=1;string s;while(is>>s){int a=s[0]-'0',b=s[1]-'0',c=s[2]-'0';if(a>BC||b>BC)continue;t|=(u128)1<<TI[a][b][c];u|=(u128)1<<TI[b][a][c];}
    for(int h=0;h<2;h++)for(int w=0;w<2;w++){unsigned r=wrefl(m,h,w);fam[0][r]=h?u:t;fam[1][r]=h?t:u;}}
  for(int rot=0;rot<2;rot++){int W=rot?3:4,H=rot?4:3;for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){Win w;w.rot=rot;w.x0=x;w.y0=y;w.mask=0;w.par=(x+y)&1;for(int s=0;s<12;s++){int a=s%4,b=s/4;w.sq[s]=(y+(rot?a:b))*8+x+(rot?b:a);w.mask|=1ull<<w.sq[s];}WN.push_back(w);}}
  NB.resize(60);for(int i=0;i<60;i++)for(int j=0;j<60;j++)if(i!=j){int in=pc(WN[i].mask&WN[j].mask);bool ok=WN[i].rot==WN[j].rot?(in>=8&&abs(WN[i].x0-WN[j].x0)+abs(WN[i].y0-WN[j].y0)==1):in==9;if(ok)NB[i].push_back(j);}}
struct Reg{u64 R;bool in[60];u128 F[60];vector<int> ws;};
static inline int comp(int a,int b,int c,int cls){return cls==0?a:cls==1?b:c;}
// from content (a,b,c) of window i to window j (difference sets A=i\j, B=j\i, I), for every new content of B a permitted split exists
// park>=0: additionally a man that may stand on colour `park` is left on the square s of A (A given without s)
static bool okL0(const array<int,3>&T,u128 G,int dA,int lA,int dI,int lI,int dB,int lB,int park,int rem){int a=T[0],b=T[1],c=T[2];
  for(int a2=0;a2<=dB&&a+a2<=CD;a2++)for(int b2=0;b2<=lB&&b+b2<=CL;b2++)for(int c2=0;a2+b2+c2<=dB+lB&&a+b+c+a2+b2+c2<=rem;c2++)for(int cls=0;cls<(park>=0?1:4);cls++){
    if(park<0&&cls<3&&comp(a,b,c,cls)==0)continue;bool ok=false;
    for(int x=(park>=0?0:3);x<(park>=0?3:4)&&!ok;x++){if(park>=0&&(x!=park||comp(a,b,c,x)==0))continue;int P=a-(x==0),Q=b-(x==1),S=c-(x==2);
     for(int la=0;la<=P&&!ok;la++)for(int lb=0;lb<=Q&&!ok;lb++)for(int lc=0;lc<=S&&!ok;lc++){if(la>dI||lb>lI||la+lb+lc>dI+lI||la+lb+lc+a2+b2+c2>6||la+a2>BC||lb+b2>BC)continue;if(park<0&&cls<3&&comp(la,lb,lc,cls)==0)continue;
       if(!(G>>TI[la+a2][lb+b2][lc+c2]&1))continue;int ea=P-la,eb=Q-lb,ec=S-lc;if(ea>dA||eb>lA||ea+eb+ec>dA+lA)continue;ok=true;}}
    if(!ok)return false;}
  return true;}
struct Key{u64 a,b,c;bool operator==(const Key&o)const{return a==o.a&&b==o.b&&c==o.c;}};struct KH{size_t operator()(const Key&k)const{u64 h=k.a*0x9e3779b97f4a7c15ull;h=(h^(h>>29)^k.b)*0xbf58476d1ce4e5b9ull;h=(h^(h>>31)^k.c)*0x94d049bb133111ebull;return h^(h>>30);}};
static unordered_map<Key,char,KH> OKM;
static bool okL(const array<int,3>&T,u128 G,u64 A,u64 I,u64 B,int park,int rem){if(rem>12)rem=12;int dA=pc(A&DK),lA=pc(A&~DK),dI=pc(I&DK),lI=pc(I&~DK),dB=pc(B&DK),lB=pc(B&~DK);
  Key k{(u64)G,(u64)(G>>64),(u64)T[0]|T[1]<<3|T[2]<<6|dA<<9|lA<<12|(u64)dI<<15|(u64)lI<<19|(u64)dB<<23|(u64)lB<<26|(u64)(park+1)<<29|(u64)rem<<32|(u64)CD<<36|(u64)CL<<40};if(OKM.size()>3000000)OKM.clear();auto it=OKM.find(k);if(it!=OKM.end())return it->second;bool r=okL0(T,G,dA,lA,dI,lI,dB,lB,park,rem);OKM[k]=r;return r;}
static bool tryset(u64 R,int rem,Reg&r,vector<int> cand){ // cand: windows; removes the worst window whenever a family collapses
  while(true){r.R=R;r.ws.clear();for(int i=0;i<60;i++)r.in[i]=false;if(cand.empty())return false;
    for(int i:cand){unsigned m=0;for(int s=0;s<12;s++)if(!(R>>WN[i].sq[s]&1))m|=1u<<s;int d=pc(WN[i].mask&R&DK),l=pc(WN[i].mask&R&~DK);u128 G=0,F=fam[WN[i].par][m];for(size_t t=0;t<TR.size();t++)if((F>>t&1)&&TR[t][0]<=min(d,CD)&&TR[t][1]<=min(l,CL)&&TR[t][0]+TR[t][1]+TR[t][2]<=min(d+l,rem))G|=(u128)1<<t;r.F[i]=G;r.in[i]=true;}
    auto lost=[&](int i){u128 G=r.F[i];u64 A=WN[i].mask&R;return ((A&DK)&&CD&&!(G>>TI[1][0][0]&1))||((A&~DK)&&CL&&!(G>>TI[0][1][0]&1))||!(G>>TI[0][0][1]&1);};
    int rm=-1;auto obs=[&](int i){return pc(WN[i].mask&~R);};
    for(int i:cand)if(lost(i)&&(rm<0||obs(i)>obs(rm)))rm=i;
    bool ch=rm<0;while(ch){ch=false;for(int i:cand){for(size_t t=1;t<TR.size();t++)if(r.F[i]>>t&1)for(int j:NB[i])if(r.in[j]){u64 I=WN[i].mask&WN[j].mask&R;if(!okL(TR[t],r.F[j],WN[i].mask&R&~I,I,WN[j].mask&R&~I,-1,rem)){r.F[i]&=~((u128)1<<t);ch=true;break;}}}
      for(int i:cand)if(lost(i)){ // blame the worst window among i and its neighbours
          int w=i;for(int j:NB[i])if(r.in[j]&&obs(j)>obs(w))w=j;if(rm<0||obs(w)>obs(rm))rm=w;}
      if(rm>=0)break;}
    if(rm>=0){cand.erase(find(cand.begin(),cand.end(),rm));continue;}
    break;}
  u64 seen=0;vector<char> v(60,0);vector<int> st={cand[0]};v[cand[0]]=1;while(!st.empty()){int i=st.back();st.pop_back();r.ws.push_back(i);seen|=WN[i].mask&R;for(int j:NB[i])if(r.in[j]&&!v[j]){v[j]=1;st.push_back(j);}}
  return r.ws.size()==cand.size()&&seen==R;}
static bool build(u64 R,int rem,Reg&r){if(!R)return false;for(int q=0;q<=4;q++){vector<int> c;for(int i=0;i<60;i++)if(pc(WN[i].mask&~R)<=q)c.push_back(i);u64 cv=0;for(int i:c)cv|=WN[i].mask&R;if(cv!=R)continue;if(tryset(R,rem,r,c))return true;}return false;}
// pigeonhole: smallest number of men such that every window of a disjoint set has a content outside its family,
// when at most BC dark and BC light bishops exist.  m0: bad content with a,b<BC; mA: a=BC; mB: b=BC.
struct Bad{int m0,mA,mB;};
static Bad badw(const Reg&r,int i){int d=pc(WN[i].mask&r.R&DK),l=pc(WN[i].mask&r.R&~DK);Bad z={99,99,99};for(int a=0;a<=BC&&a<=d;a++)for(int b=0;b<=BC&&b<=l;b++)for(int c=0;a+b+c<=d+l;c++){bool in=a+b+c<=6&&(r.F[i]>>TI[a][b][c]&1);if(in)continue;int n=a+b+c;if(a<BC&&b<BC)z.m0=min(z.m0,n);if(a==BC)z.mA=min(z.mA,n);if(b==BC)z.mB=min(z.mB,n);}return z;}
static int minAll(const vector<Bad>&v){int base=0;for(auto&z:v)base+=min(z.m0,99);int bst=base;int n=v.size();for(int i=0;i<n;i++){bst=min(bst,base-v[i].m0+min(v[i].mA,v[i].mB));for(int j=0;j<n;j++)if(j!=i)bst=min(bst,base-v[i].m0-v[j].m0+v[i].mA+v[j].mB);}return bst;}
static long pigc;static void pigr(const Reg&r,const vector<Bad>&bw,size_t k,u64 used,vector<Bad>&v){if(++pigc>200000)return;if(v.size())best=max(best,minAll(v));if(v.size()>=4)return;for(size_t q=k;q<r.ws.size();q++){int i=r.ws[q];if(WN[i].mask&used&r.R)continue;v.push_back(bw[q]);pigr(r,bw,q+1,used|(WN[i].mask&r.R),v);v.pop_back();}}
static void pig(const Reg&r,size_t,u64,int){vector<Bad> bw,v;for(int i:r.ws)bw.push_back(badw(r,i));pigc=0;pigr(r,bw,0,0,v);}
static bool parkOK(const Reg&r,const Reg&q,int s,int rem){int col=DK>>s&1?0:1;
  for(int x=0;x<3;x++){if(x==1-col)continue;bool found=false;int scd=CD,scl=CL;struct Rs{int a,b;~Rs(){CD=a;CL=b;}}rs{scd,scl};
   // rule: a non-bishop is parked only when no bishop of the colour of s is left in the region
   if(x==2){if(col==0)CD=0;else CL=0;}for(int i:r.ws)if(!found&&(WN[i].mask>>s&1)){bool all=true;for(size_t t=1;all&&t<TR.size();t++)if(r.F[i]>>t&1){auto T=TR[t];if(comp(T[0],T[1],T[2],x)==0||T[0]>CD||T[1]>CL)continue;bool ok=false;
      if(q.in[i]&&(q.F[i]>>TI[T[0]-(x==0)][T[1]-(x==1)][T[2]-(x==2)]&1))ok=true;
      for(int j:NB[i])if(!ok&&r.in[j]&&q.in[j]&&!(WN[j].mask>>s&1)){u64 I=WN[i].mask&WN[j].mask&r.R;if(okL(T,q.F[j],WN[i].mask&r.R&~I&~(1ull<<s),I,WN[j].mask&r.R&~I,x,rem))ok=true;}
      if(!ok)all=false;}
    if(all)found=true;}
   if(!found)return false;}
  return true;}

struct RLres{vector<pair<int,u128>> fw;/* windows of the start system with their families */bool ok=false;u64 R=0;int amax=0,k3=0;vector<int> ord;};
// largest part of R covered by a linked system of windows with at most q squares outside R
static u64 coreq(u64 R,int q){while(R){vector<int> c;for(int i=0;i<60;i++)if(pc(WN[i].mask&~R)<=q)c.push_back(i);if(c.empty())return 0;Reg r;
    // take the biggest linked component
    vector<char> v(60,0);u64 best=0;vector<int> bc;vector<char> isc(60,0);for(int i:c)isc[i]=1;for(int i:c)if(!v[i]){vector<int> st={i},w;v[i]=1;u64 m=0;while(!st.empty()){int x=st.back();st.pop_back();w.push_back(x);m|=WN[x].mask&R;for(int j:NB[x])if(isc[j]&&!v[j]){v[j]=1;st.push_back(j);}}if(pc(m)>pc(best)){best=m;bc=w;}}
    if(best!=R){R=best;continue;}
    if(tryset(R,12,r,bc))return R;
    u64 m=0;for(int i:r.ws)m|=WN[i].mask&R;// component found by tryset
    if(m==R||!m)return 0;R=m;}
  return 0;}
static bool wrongOK(const Reg&b,bool dk,int rem2){for(int i:b.ws){bool g=true;int l=pc(WN[i].mask&b.R&(dk?~DK:DK));for(int k2=0;k2<=min(dk?CL:CD,min(l,rem2));k2++)if(!(b.F[i]>>(dk?TI[0][k2][0]:TI[k2][0][0])&1))g=false;if(g)return true;}return false;}
// parking order for at most amax men. On failure returns false; ord = squares parked so far
static bool serves(const vector<int>&ord,int amax){for(int d=0;d<=BC;d++)for(int l=0;l<=BC&&d+l<=amax;l++){int c=amax-d-l,D=d,L=l;for(size_t i=0;i<ord.size()&&c+D+L>0;i++){bool dk=DK>>ord[i]&1;if(dk?D:L){dk?D--:L--;}else if(c)c--;}if(c+D+L)return false;}return true;}
static int pkey(int s,int mode,int cov){int x=s%8,y=s/8;switch(mode){case 0:return cov;case 1:return y*8+x;case 2:return (7-y)*8+x;case 3:return x*8+y;case 4:return (7-x)*8+y;case 5:return (x+y)*8+cov;case 6:return (14-x-y)*8+cov;case 7:return (7+x-y)*8+cov;case 8:return (7-x+y)*8+cov;case 9:return y*8+7-x;case 10:return (7-y)*8+7-x;case 11:return x*8+7-y;default:return (7-x)*8+7-y;}}
static bool parkOrder1(u64 R,int amax,vector<int>&ord,int mode){ord.clear();u64 cur=R;Reg a;struct Rst{~Rst(){CD=CL=BC;}}rst;CD=CL=BC;int nd=0,nl=0;if(!build(R,min(12,max(BC,amax)),a))return false;
  while(true){if(serves(ord,amax))return true;int k=ord.size(),rem=max(max(1,max(BC-nd,BC-nl)),amax-k),rem2=max(max(1,max(BC-nd,BC-nl)),amax-k-1);
    CD=max(0,BC-nd);CL=max(0,BC-nl);if(!build(cur,min(rem,12),a))return false;
    vector<pair<int,int>> c;for(int s=0;s<64;s++)if(cur>>s&1){int n=0;for(int i:a.ws)n+=WN[i].mask>>s&1;c.push_back({pkey(s,mode,n),s});}sort(c.begin(),c.end());bool found=false;Reg b;int tries=0;
    for(auto&z:c){int s=z.second;if(++tries>25)break;bool dk=DK>>s&1;int cd=CD,cl=CL;CD=max(0,BC-nd-dk);CL=max(0,BC-nl-!dk);bool g=build(cur&~(1ull<<s),min(rem2,12),b)&&wrongOK(b,dk,rem2);
      // the park step itself: contents with the old bounds, results with the new ones are contents with one man less
      CD=cd;CL=cl;if(!g||!parkOK(a,b,s,min(rem,12)))continue;ord.push_back(s);cur&=~(1ull<<s);if(dk)nd++;else nl++;found=true;break;}
    if(!found)return false;}}
static int servesUpTo(const vector<int>&o,int am){while(am>0&&!serves(o,am))am--;return am;}
static bool parkOrder(u64 R,int amax,vector<int>&ord){vector<int> bo;int bs=-1;for(int m=0;m<13;m++){vector<int> o;if(parkOrder1(R,amax,o,m)){ord=o;return true;}int s=servesUpTo(o,amax);if(s>bs){bs=s;bo=o;}}ord=bo;return false;}
static RLres RL(u64 R0,int want,bool usepig=true){RLres best;for(int q=0;q<=3;q++){u64 R=coreq(R0,q);if(!R)continue;Reg r;if(!build(R,12,r))continue;::best=0;pig(r,0,0,0);int am=usepig?min(::best-1,want):min(want,pc(R)-6);
    if(best.ok&&(best.amax>am||(best.amax==am&&pc(best.R)>=pc(R))))continue;
    while(am>=3){vector<int> o;bool pk=parkOrder(R,am,o);if(pk){if(!best.ok||am>best.amax||(am==best.amax&&pc(R)>pc(best.R))){best.ok=true;best.R=R;best.amax=am;best.ord=o;best.fw.clear();{Reg r2;build(R,min(12,max(BC,am)),r2);for(int i:r2.ws)best.fw.push_back({i,r2.F[i]});}}break;}int am2=am-1;while(am2>=3&&!serves(o,am2))am2--;am=am2;}}
  return best;}

// is window mask w (obstacle free) part of the start system, with every content of at most 5 men and at most 3 bishops per square colour permitted?
static bool startWin(const RLres&r,u64 w){for(auto&p:r.fw)if(WN[p.first].mask==w){if(w&~r.R)return false;for(auto&T:TR)if(T[0]<=3&&T[1]<=3&&T[0]+T[1]+T[2]<=5&&!(p.second>>TI[T[0]][T[1]][T[2]]&1))return false;return true;}return false;}
