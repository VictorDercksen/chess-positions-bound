// Compaction lemma on a rectangle W x H (no obstacles, outside = blocked).  Windows 4x3/3x4 inside, families from gc6b.txt (a,b<=4,total<=6).
// Checks that every placement of at most amax men (at most 4 bishops per square colour) is connected, inside the rectangle, to one where the
// men stand on the first squares of a fixed parking order.
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;typedef unsigned __int128 u128;static const int BC=4;
static vector<array<int,3>> TR;static int TI[6][6][8];static u128 fam[2][4096];
static unsigned wrefl(unsigned m,int h,int w){unsigned r=0;for(int s=0;s<12;s++)if(m>>s&1){int x=s%4,y=s/4;if(h)x=3-x;if(w)y=2-y;r|=1u<<(y*4+x);}return r;}
static int pc(u64 x){return __builtin_popcountll(x);}static const u64 DK=0xAA55AA55AA55AA55ull;
struct Win{int rot,x0,y0;u64 mask;int sq[12];int par;};
static vector<Win> WN;static vector<vector<int>> NB;
static void load(const char*fn){memset(TI,-1,sizeof TI);for(int n=0;n<=6;n++)for(int a=0;a<=BC&&a<=n;a++)for(int b=0;b<=BC&&a+b<=n;b++){TI[a][b][n-a-b]=TR.size();TR.push_back({a,b,n-a-b});}
  ifstream f(fn);string l;while(getline(f,l)){istringstream is(l);unsigned m,z;is>>m>>z;if(z)continue;u128 t=1,u=1;string s;while(is>>s){int a=s[0]-'0',b=s[1]-'0',c=s[2]-'0';t|=(u128)1<<TI[a][b][c];u|=(u128)1<<TI[b][a][c];}
    for(int h=0;h<2;h++)for(int w=0;w<2;w++){unsigned r=wrefl(m,h,w);fam[0][r]=h?u:t;fam[1][r]=h?t:u;}}
  for(int rot=0;rot<2;rot++){int W=rot?3:4,H=rot?4:3;for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){Win w;w.rot=rot;w.x0=x;w.y0=y;w.mask=0;w.par=(x+y)&1;for(int s=0;s<12;s++){int a=s%4,b=s/4;w.sq[s]=(y+(rot?a:b))*8+x+(rot?b:a);w.mask|=1ull<<w.sq[s];}WN.push_back(w);}}
  NB.resize(60);for(int i=0;i<60;i++)for(int j=0;j<60;j++)if(i!=j){int in=pc(WN[i].mask&WN[j].mask);bool ok=WN[i].rot==WN[j].rot?(in>=8&&abs(WN[i].x0-WN[j].x0)+abs(WN[i].y0-WN[j].y0)==1):in==9;if(ok)NB[i].push_back(j);}}
struct Reg{u64 R;bool in[60];u128 F[60];vector<int> ws;};
static inline int comp(int a,int b,int c,int cls){return cls==0?a+c:cls==1?b+c:1;}
// from content (a,b,c) of window i to window j (difference sets A=i\j, B=j\i, I), for every new content of B a permitted split exists
// park>=0: additionally a man that may stand on colour `park` is left on the square s of A (A given without s)
static bool okL(const array<int,3>&T,u128 G,u64 A,u64 I,u64 B,int park,int rem){int a=T[0],b=T[1],c=T[2];int dA=pc(A&DK),lA=pc(A&~DK),dI=pc(I&DK),lI=pc(I&~DK),dB=pc(B&DK),lB=pc(B&~DK);
  for(int a2=0;a2<=dB&&a+a2<=BC;a2++)for(int b2=0;b2<=lB&&b+b2<=BC;b2++)for(int c2=0;a2+b2+c2<=dB+lB&&a+b+c+a2+b2+c2<=rem;c2++)for(int cls=0;cls<(park>=0?1:3);cls++){
    if(park<0&&cls<2&&comp(a,b,c,cls)==0)continue;bool ok=false;
    for(int x=(park>=0?0:3);x<(park>=0?3:4)&&!ok;x++){if(park>=0&&((x==0&&(park==1||!a))||(x==1&&(park==0||!b))||(x==2&&!c)))continue;int P=a-(x==0),Q=b-(x==1),S=c-(x==2);
     for(int la=0;la<=P&&!ok;la++)for(int lb=0;lb<=Q&&!ok;lb++)for(int lc=0;lc<=S&&!ok;lc++){if(la>dI||lb>lI||la+lb+lc>dI+lI||la+lb+lc+a2+b2+c2>6||la+a2>BC||lb+b2>BC)continue;if(park<0&&comp(la,lb,lc,cls)==0&&cls<2)continue;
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
static bool build(u64 R,int rem,Reg&r){for(int q=0;q<=4;q++){vector<int> c;for(int i=0;i<60;i++)if(pc(WN[i].mask&~R)<=q)c.push_back(i);u64 cv=0;for(int i:c)cv|=WN[i].mask&R;if(cv!=R)continue;if(tryset(R,rem,r,c))return true;}return false;}
static int capw(u128 G,int d,int l,int rem){for(int n=1;n<=6;n++)for(int a=0;a<=BC&&a<=n&&a<=d;a++)for(int b=0;b<=BC&&a+b<=n&&b<=l;b++)if(n<=min(d+l,rem)&&!(G>>TI[a][b][n-a-b]&1))return n-1;return 6;}
static int best;static void pig(const Reg&r,size_t k,u64 used,int s){best=max(best,s);for(size_t q=k;q<r.ws.size();q++){int i=r.ws[q];if(WN[i].mask&used&r.R)continue;int c=capw(r.F[i],pc(WN[i].mask&r.R&DK),pc(WN[i].mask&r.R&~DK),6);pig(r,q+1,used|(WN[i].mask&r.R),s+c+1);}}
static bool parkOK(const Reg&r,const Reg&q,int s,int rem){int col=DK>>s&1?0:1;for(int i:r.ws)if(WN[i].mask>>s&1){bool all=true;for(size_t t=1;all&&t<TR.size();t++)if(r.F[i]>>t&1){auto T=TR[t];if(comp(T[0],T[1],T[2],col)==0)continue;bool ok=false;
      if(q.in[i]){if(T[2]&&(q.F[i]>>TI[T[0]][T[1]][T[2]-1]&1))ok=true;if(col==0&&T[0]&&(q.F[i]>>TI[T[0]-1][T[1]][T[2]]&1))ok=true;if(col==1&&T[1]&&(q.F[i]>>TI[T[0]][T[1]-1][T[2]]&1))ok=true;}
      for(int j:NB[i])if(!ok&&r.in[j]&&q.in[j]&&!(WN[j].mask>>s&1)){u64 I=WN[i].mask&WN[j].mask&r.R;if(okL(T,q.F[j],WN[i].mask&r.R&~I&~(1ull<<s),I,WN[j].mask&r.R&~I,col,rem))ok=true;}
      if(!ok)all=false;}if(all)return true;}return false;}
int main(int argc,char**argv){load("gc6b.txt");int W=atoi(argv[1]),H=atoi(argv[2]);int force=argc>3?atoi(argv[3]):99;u64 R=0;for(int y=0;y<H;y++)for(int x=0;x<W;x++)R|=1ull<<(y*8+x);
  Reg r;bool ok=build(R,12,r);if(!ok){puts("start region fails");return 0;}best=0;pig(r,0,0,0);int amax=best-1;if(force<99)amax=force;printf("%dx%d windows %zu, amax (pigeonhole) %d\n",W,H,r.ws.size(),amax);
  // greedy parking: squares by rows from the bottom, with backtracking inside the first two unfinished rows
  vector<int> ord;u64 cur=R;while(true){int k=ord.size();int rem=max(4,amax-k),rem2=max(4,amax-k-1);bool found=false;Reg a,b;if(!build(cur,min(rem,12),a)){puts("??");break;}
    vector<pair<int,int>> c;for(int s=0;s<64;s++)if(cur>>s&1){int x=s%8,y=s/8;c.push_back({y*100+min(x,W-1-x)*10+x,s});}sort(c.begin(),c.end());
    for(auto&z:c){int s=z.second;if(!build(cur&~(1ull<<s),min(rem2,12),b))continue;bool dk=DK>>s&1;bool wok=false;/* case without a suitable man: only bishops of the other colour (at most 4) are left; some window must accept them all */for(int i:b.ws){bool g=true;int l=pc(WN[i].mask&b.R&(dk?~DK:DK));for(int k2=0;k2<=min(4,min(l,rem2));k2++)if(!(b.F[i]>>(dk?TI[0][k2][0]:TI[k2][0][0])&1))g=false;if(g)wok=true;}if(!wok)continue;if(!parkOK(a,b,s,min(rem,12)))continue;ord.push_back(s);cur&=~(1ull<<s);found=true;break;}
    if(!found)break;}
  printf("parked %zu:",ord.size());for(int s:ord)printf(" %c%d",'a'+s%8,s/8+1);puts("");
  // which amax can be served: simulate the parking rule for every material
  int serve=0;for(int A=1;A<=amax;A++){int worst=0;bool good=true;for(int d=0;d<=4;d++)for(int l=0;l<=4&&d+l<=A;l++){int c=A-d-l,D=d,L=l;size_t i=0;for(;i<ord.size()&&c+D+L>0;i++){bool dk=DK>>ord[i]&1;if(dk?D:L){dk?D--:L--;}else if(c)c--;}if(c+D+L)good=false;worst=max(worst,(int)i);}if(good){serve=A;printf(" A=%d last square %d;",A,worst);}}
  printf("\nserves up to %d men\n",serve);}
