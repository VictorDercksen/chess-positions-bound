#pragma once
// RL: region lemma. see REPORT.md
// Compaction lemma on a rectangle W x H (no obstacles, outside = blocked).  Windows 4x3/3x4 inside, families from gc6b.txt (a,b<=4,total<=6).
// Checks that every placement of at most amax men (at most 4 bishops per square colour) is connected, inside the rectangle, to one where the
// men stand on the first squares of a fixed parking order.
#include <bits/stdc++.h>
using namespace std;static int best;typedef uint64_t u64;typedef unsigned __int128 u128;static const int BC=4;
static vector<array<int,3>> TR;static int TI[6][6][8];static u128 fam[2][4096];
static unsigned wrefl(unsigned m,int h,int w){unsigned r=0;for(int s=0;s<12;s++)if(m>>s&1){int x=s%4,y=s/4;if(h)x=3-x;if(w)y=2-y;r|=1u<<(y*4+x);}return r;}
static int pc(u64 x){return __builtin_popcountll(x);}static const u64 DK=0xAA55AA55AA55AA55ull;
struct Win{int rot,x0,y0;u64 mask;int sq[12];int par;};
static vector<Win> WN;static vector<vector<int>> NB;
static void load(const char*fn){memset(TI,-1,sizeof TI);for(int n=0;n<=6;n++)for(int a=0;a<=BC&&a<=n;a++)for(int b=0;b<=BC&&a+b<=n;b++){TI[a][b][n-a-b]=TR.size();TR.push_back({a,b,n-a-b});}
  ifstream f(fn);string l;while(getline(f,l)){istringstream is(l);unsigned m,z;is>>m>>z;if(z)continue;u128 t=1,u=1;string s;while(is>>s){int a=s[0]-'0',b=s[1]-'0',c=s[2]-'0';if(a>BC||b>BC)continue;t|=(u128)1<<TI[a][b][c];u|=(u128)1<<TI[b][a][c];}
    for(int h=0;h<2;h++)for(int w=0;w<2;w++){unsigned r=wrefl(m,h,w);fam[0][r]=h?u:t;fam[1][r]=h?t:u;}}
  for(int rot=0;rot<2;rot++){int W=rot?3:4,H=rot?4:3;for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){Win w;w.rot=rot;w.x0=x;w.y0=y;w.mask=0;w.par=(x+y)&1;for(int s=0;s<12;s++){int a=s%4,b=s/4;w.sq[s]=(y+(rot?a:b))*8+x+(rot?b:a);w.mask|=1ull<<w.sq[s];}WN.push_back(w);}}
  NB.resize(60);for(int i=0;i<60;i++)for(int j=0;j<60;j++)if(i!=j){int in=pc(WN[i].mask&WN[j].mask);bool ok=WN[i].rot==WN[j].rot?(in>=8&&abs(WN[i].x0-WN[j].x0)+abs(WN[i].y0-WN[j].y0)==1):in==9;if(ok)NB[i].push_back(j);}}
struct Reg{u64 R;bool in[60];u128 F[60];vector<int> ws;};
static inline int comp(int a,int b,int c,int cls){return cls==0?a:cls==1?b:c;}
// from content (a,b,c) of window i to window j (difference sets A=i\j, B=j\i, I), for every new content of B a permitted split exists
// park>=0: additionally a man that may stand on colour `park` is left on the square s of A (A given without s)
static bool okL(const array<int,3>&T,u128 G,u64 A,u64 I,u64 B,int park,int rem){int a=T[0],b=T[1],c=T[2];int dA=pc(A&DK),lA=pc(A&~DK),dI=pc(I&DK),lI=pc(I&~DK),dB=pc(B&DK),lB=pc(B&~DK);
  for(int a2=0;a2<=dB&&a+a2<=BC;a2++)for(int b2=0;b2<=lB&&b+b2<=BC;b2++)for(int c2=0;a2+b2+c2<=dB+lB&&a+b+c+a2+b2+c2<=rem;c2++)for(int cls=0;cls<(park>=0?1:4);cls++){
    if(park<0&&cls<3&&comp(a,b,c,cls)==0)continue;bool ok=false;
    for(int x=(park>=0?0:3);x<(park>=0?3:4)&&!ok;x++){if(park>=0&&(x!=park||comp(a,b,c,x)==0))continue;int P=a-(x==0),Q=b-(x==1),S=c-(x==2);
     for(int la=0;la<=P&&!ok;la++)for(int lb=0;lb<=Q&&!ok;lb++)for(int lc=0;lc<=S&&!ok;lc++){if(la>dI||lb>lI||la+lb+lc>dI+lI||la+lb+lc+a2+b2+c2>6||la+a2>BC||lb+b2>BC)continue;if(park<0&&cls<3&&comp(la,lb,lc,cls)==0)continue;
       if(!(G>>TI[la+a2][lb+b2][lc+c2]&1))continue;int ea=P-la,eb=Q-lb,ec=S-lc;if(ea>dA||eb>lA||ea+eb+ec>dA+lA)continue;ok=true;}}
    if(!ok)return false;}
  return true;}
static bool tryset(u64 R,int rem,Reg&r,vector<int> cand){ // cand: windows; removes the worst window whenever a family collapses
  while(true){r.R=R;r.ws.clear();for(int i=0;i<60;i++)r.in[i]=false;if(cand.empty())return false;
    for(int i:cand){unsigned m=0;for(int s=0;s<12;s++)if(!(R>>WN[i].sq[s]&1))m|=1u<<s;int d=pc(WN[i].mask&R&DK),l=pc(WN[i].mask&R&~DK);u128 G=0,F=fam[WN[i].par][m];for(size_t t=0;t<TR.size();t++)if((F>>t&1)&&TR[t][0]<=d&&TR[t][1]<=l&&TR[t][0]+TR[t][1]+TR[t][2]<=min(d+l,rem))G|=(u128)1<<t;r.F[i]=G;r.in[i]=true;}
    auto lost=[&](int i){u128 G=r.F[i];u64 A=WN[i].mask&R;return ((A&DK)&&!(G>>TI[1][0][0]&1))||((A&~DK)&&!(G>>TI[0][1][0]&1))||!(G>>TI[0][0][1]&1);};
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
static int capw(u128 G,int d,int l,int rem){for(int n=1;n<=6;n++)for(int a=0;a<=BC&&a<=n&&a<=d;a++)for(int b=0;b<=BC&&a+b<=n&&b<=l;b++)if(n<=min(d+l,rem)&&!(G>>TI[a][b][n-a-b]&1))return n-1;return 6;}
static void pig(const Reg&r,size_t k,u64 used,int s){best=max(best,s);for(size_t q=k;q<r.ws.size();q++){int i=r.ws[q];if(WN[i].mask&used&r.R)continue;int c=capw(r.F[i],pc(WN[i].mask&r.R&DK),pc(WN[i].mask&r.R&~DK),6);pig(r,q+1,used|(WN[i].mask&r.R),s+c+1);}}
static bool parkOK(const Reg&r,const Reg&q,int s,int rem){int col=DK>>s&1?0:1;
  for(int x=0;x<3;x++){if(x==1-col)continue;bool found=false;for(int i:r.ws)if(!found&&(WN[i].mask>>s&1)){bool all=true;for(size_t t=1;all&&t<TR.size();t++)if(r.F[i]>>t&1){auto T=TR[t];if(comp(T[0],T[1],T[2],x)==0)continue;bool ok=false;
      if(q.in[i]&&(q.F[i]>>TI[T[0]-(x==0)][T[1]-(x==1)][T[2]-(x==2)]&1))ok=true;
      for(int j:NB[i])if(!ok&&r.in[j]&&q.in[j]&&!(WN[j].mask>>s&1)){u64 I=WN[i].mask&WN[j].mask&r.R;if(okL(T,q.F[j],WN[i].mask&r.R&~I&~(1ull<<s),I,WN[j].mask&r.R&~I,x,rem))ok=true;}
      if(!ok)all=false;}
    if(all)found=true;}
   if(!found)return false;}
  return true;}

struct RLres{bool ok=false;u64 R=0;int amax=0,k3=0;vector<int> ord;};
// largest part of R covered by a linked system of windows with at most q squares outside R
static u64 coreq(u64 R,int q){while(R){vector<int> c;for(int i=0;i<60;i++)if(pc(WN[i].mask&~R)<=q)c.push_back(i);if(c.empty())return 0;Reg r;
    // take the biggest linked component
    vector<char> v(60,0);u64 best=0;vector<int> bc;vector<char> isc(60,0);for(int i:c)isc[i]=1;for(int i:c)if(!v[i]){vector<int> st={i},w;v[i]=1;u64 m=0;while(!st.empty()){int x=st.back();st.pop_back();w.push_back(x);m|=WN[x].mask&R;for(int j:NB[x])if(isc[j]&&!v[j]){v[j]=1;st.push_back(j);}}if(pc(m)>pc(best)){best=m;bc=w;}}
    if(best!=R){R=best;continue;}
    if(tryset(R,12,r,bc))return R;
    u64 m=0;for(int i:r.ws)m|=WN[i].mask&R;// component found by tryset
    if(m==R||!m)return 0;R=m;}
  return 0;}
static bool wrongOK(const Reg&b,bool dk,int rem2){for(int i:b.ws){bool g=true;int l=pc(WN[i].mask&b.R&(dk?~DK:DK));for(int k2=0;k2<=min(BC,min(l,rem2));k2++)if(!(b.F[i]>>(dk?TI[0][k2][0]:TI[k2][0][0])&1))g=false;if(g)return true;}return false;}
// parking order for at most amax men; returns false if none was found
static bool parkOrder(u64 R,int amax,vector<int>&ord){ord.clear();u64 cur=R;int need=0;Reg a;if(!build(R,min(12,max(BC,amax)),a))return false;
  while(true){ // enough?
    bool good=true;for(int d=0;d<=BC&&good;d++)for(int l=0;l<=BC&&d+l<=amax&&good;l++){int c=amax-d-l,D=d,L=l;for(size_t i=0;i<ord.size()&&c+D+L>0;i++){bool dk=DK>>ord[i]&1;if(dk?D:L){dk?D--:L--;}else if(c)c--;}if(c+D+L)good=false;}
    if(good)return true;int k=ord.size(),rem=max(BC,amax-k),rem2=max(BC,amax-k-1);
    vector<pair<int,int>> c;for(int s=0;s<64;s++)if(cur>>s&1){int n=0;for(int i:a.ws)n+=WN[i].mask>>s&1;c.push_back({n,s});}sort(c.begin(),c.end());bool found=false;Reg b;
    for(auto&z:c){int s=z.second;if(!build(cur&~(1ull<<s),min(rem2,12),b))continue;if(!wrongOK(b,DK>>s&1,rem2))continue;if(!parkOK(a,b,s,min(rem,12)))continue;ord.push_back(s);cur&=~(1ull<<s);a=b;found=true;break;}
    if(!found)return false;}}
static RLres RL(u64 R0,int want){RLres best;for(int q=0;q<=3;q++){u64 R=coreq(R0,q);if(!R)continue;Reg r;if(!build(R,12,r))continue;::best=0;pig(r,0,0,0);int am=min(::best-1,want);
    if(best.ok&&(best.amax>am||(best.amax==am&&pc(best.R)>=pc(R))))continue;
    while(am>=3){vector<int> o;if(parkOrder(R,am,o)){if(!best.ok||am>best.amax||(am==best.amax&&pc(R)>pc(best.R))){best.ok=true;best.R=R;best.amax=am;best.ord=o;}break;}am--;}}
  return best;}
