// Free region connectivity, abstract check on obstacle sets.  See REPORT.md section "FRC".
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;
// triple index a*4*8.. : a,b in 0..3, c in 0..7 -> bit in 128-bit
struct TS{u64 w[2]={0,0};bool has(int a,int b,int c)const{int i=(a*4+b)*8+c;return w[i>>6]>>(i&63)&1;}void add(int a,int b,int c){int i=(a*4+b)*8+c;w[i>>6]|=1ull<<(i&63);}bool operator==(const TS&o)const{return w[0]==o.w[0]&&w[1]==o.w[1];}bool any()const{return w[0]|w[1];}};
static TS CT[4096]; // complete triples in window coordinates (a: x+y even)
static inline unsigned wrefl(unsigned m,int h,int w){unsigned r=0;for(int s=0;s<12;s++)if(m>>s&1){int x=s%4,y=s/4;if(h)x=3-x;if(w)y=2-y;r|=1u<<(y*4+x);}return r;}
static void loadCT(const char*fn,const char*fn6){
  for(int pass=0;pass<2;pass++){ifstream f(pass?fn6:fn);string l;while(getline(f,l)){istringstream is(l);unsigned m;is>>m;TS t;string s;t.add(0,0,0);while(is>>s)t.add(s[0]-'0',s[1]-'0',s[2]-'0');
   for(int h=0;h<2;h++)for(int w=0;w<2;w++){TS u;for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<8;c++)if(t.has(a,b,c)){if(h)u.add(b,a,c);else u.add(a,b,c);}CT[wrefl(m,h,w)]=u;}}}}
struct Win{int x0,y0,rot;u64 mask;int sq[12];int par;};
static vector<Win> WN; static const u64 DARK=0xAA55AA55AA55AA55ull; // (x+y) even
struct Lk{int to;int geo;};
static vector<vector<Lk>> NB;
static void initWin(){for(int rot=0;rot<2;rot++){int W=rot?3:4,H=rot?4:3;for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){Win w;w.x0=x;w.y0=y;w.rot=rot;w.mask=0;w.par=(x+y)&1;for(int s=0;s<12;s++){int a=s%4,b=s/4;int X=x+(rot?b:a),Y=y+(rot?a:b);w.sq[s]=Y*8+X;w.mask|=1ull<<w.sq[s];}WN.push_back(w);}}
  NB.resize(WN.size());for(size_t i=0;i<WN.size();i++)for(size_t j=0;j<WN.size();j++)if(i!=j){int in=__builtin_popcountll(WN[i].mask&WN[j].mask);if(in>=6)NB[i].push_back({(int)j,in});}}
static inline unsigned relmask(const Win&w,u64 O){unsigned r=0;for(int s=0;s<12;s++)if(O>>w.sq[s]&1)r|=1u<<s;return r;}
// absolute-colour triple set of a window
static inline TS absT(const Win&w,unsigned m){TS t=CT[m];if(!w.par)return t;TS u;for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<8;c++)if(t.has(a,b,c))u.add(b,a,c);return u;}
// link check: from every T in G(w), every content of N'=w'\w, every carried class -> result in G(w')
// depends only on: G(w),G(w'), counts dark/light free squares of w\I, I, N'
struct LKey{TS g,h;int dA,lA,dI,lI,dN,lN;};
static bool linkOK(const TS&g,const TS&h,int dA,int lA,int dI,int lI,int dN,int lN){
  for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<8;c++){if(!g.has(a,b,c)||a+b+c==0)continue;
    for(int a2=0;a2<=dN&&a+a2<=3;a2++)for(int b2=0;b2<=lN&&b+b2<=3;b2++)for(int c2=0;a2+b2+c2<=dN+lN;c2++){
      for(int x=0;x<3;x++){if((x==0&&!a)||(x==1&&!b)||(x==2&&!c))continue;
        bool ok=false;
        for(int la=(x==0);la<=a&&!ok;la++)for(int lb=(x==1);lb<=b&&!ok;lb++)for(int lc=(x==2);lc<=c&&!ok;lc++){
          if(la+a2>3||lb+b2>3||lc+c2>7)continue; if(!h.has(la+a2,lb+b2,lc+c2))continue;
          if(la>dI||lb>lI||la+lb+lc>dI+lI)continue; int ea=a-la,eb=b-lb,ec=c-lc; if(ea>dA||eb>lA||ea+eb+ec>dA+lA)continue; ok=true;}
        if(!ok)return false;}}}
  return true;}
struct H128{size_t operator()(const array<u64,5>&a)const{u64 h=0;for(u64 x:a){h^=x+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);h*=0xff51afd7ed558ccdull;}return h;}};
static unordered_map<array<u64,5>,bool,H128> LM;
static bool linkC(const TS&g,const TS&h,int dA,int lA,int dI,int lI,int dN,int lN){array<u64,5> k={g.w[0],g.w[1],h.w[0],h.w[1],(u64)(dA|lA<<4|dI<<8|lI<<12|dN<<16|lN<<20)};auto it=LM.find(k);if(it!=LM.end())return it->second;bool r=linkOK(g,h,dA,lA,dI,lI,dN,lN);LM[k]=r;return r;}
static int fullcap(const TS&t){for(int n=1;n<=7;n++)for(int a=0;a<=3&&a<=n;a++)for(int b=0;b<=3&&a+b<=n;b++)if(!t.has(a,b,n-a-b))return n-1;return 7;}
struct Clu{u64 core=0;vector<int> w;int pig=0;/* any <=pig men in core => some window sparse*/};
// best cluster of windows for obstacle set O
static Clu cluster(u64 O){int N=WN.size();static vector<TS> T;static vector<int> cap;T.assign(N,TS());cap.assign(N,0);vector<char> use(N,0);
  for(int i=0;i<N;i++){unsigned m=relmask(WN[i],O);if(__builtin_popcount(m)>7)continue;T[i]=absT(WN[i],m);cap[i]=fullcap(T[i]);use[i]=cap[i]>=1;}
  vector<vector<int>> adj(N);
  for(int i=0;i<N;i++)if(use[i])for(auto&l:NB[i]){int j=l.to;if(!use[j]||j<i)continue;u64 A=WN[i].mask&~O,B=WN[j].mask&~O,I=A&B;auto pc=[](u64 x){return __builtin_popcountll(x);};
     int dI=pc(I&DARK),lI=pc(I&~DARK);u64 X=A&~I,Y=B&~I;int dX=pc(X&DARK),lX=pc(X&~DARK),dY=pc(Y&DARK),lY=pc(Y&~DARK);
     if(linkC(T[i],T[j],dX,lX,dI,lI,dY,lY)&&linkC(T[j],T[i],dY,lY,dI,lI,dX,lX)){adj[i].push_back(j);adj[j].push_back(i);}}
  Clu best;vector<char> seen(N,0);
  for(int i=0;i<N;i++)if(use[i]&&!seen[i]){vector<int> q={i};seen[i]=1;u64 c=0;for(size_t k=0;k<q.size();k++){c|=WN[q[k]].mask&~O;for(int j:adj[q[k]])if(!seen[j]){seen[j]=1;q.push_back(j);}}
    if(__builtin_popcountll(c)>__builtin_popcountll(best.core)){best.core=c;best.w=q;}}
  // pigeonhole: greedy + small search over disjoint windows maximizing sum(cap+1)
  vector<int> o=best.w;sort(o.begin(),o.end(),[&](int a,int b){return cap[a]>cap[b];});int bp=0;
  function<void(size_t,u64,int,int)> rec=[&](size_t k,u64 u,int s,int d){if(s>bp)bp=s;if(d==0||bp>=24)return;for(size_t i=k;i<o.size();i++){if(s+d*(cap[o[i]]+1)<=bp)return;if(WN[o[i]].mask&u&~O)continue;rec(i+1,u|WN[o[i]].mask,s+cap[o[i]]+1,d-1);if(bp>=24)return;}};
  rec(0,0,0,4);best.pig=bp-1;return best;}
