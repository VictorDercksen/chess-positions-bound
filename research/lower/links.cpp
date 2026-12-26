// (1) For every canonical node (pair of kings): all tempo dominoes used by steps at this node can be changed into each other.
// (2) For every configuration of classD.txt and every pair of tempo lines: region check with the two reserved squares, start window inside C0, and a change
//     to the tempo dominoes of some step that starts at this node (or, for the hub, of the schedule).
#include "walk.hpp"
struct Cf{int a,b;u64 C0;int A0;vector<int> L;vector<u64> W;set<int> g[2];King K[2];};
static vector<Cf> rd(const char*fn){vector<Cf> v;ifstream f(fn);string l;int side=0;while(getline(f,l)){istringstream is(l);string t;is>>t;if(t=="CLASS"){v.emplace_back();side=0;auto&c=v.back();unsigned long long m;int o;is>>c.a>>c.b>>o>>m>>c.A0;c.C0=m;c.K[0]=mkKing(c.a);c.K[1]=mkKing(c.b);}else if(t=="L"){int x;while(is>>x)v.back().L.push_back(x);}else if(t=="W"){unsigned long long m;while(is>>m)v.back().W.push_back(m);}else if(t=="T"){int n;is>>n;for(int k=0;k<n;k++){getline(f,l);istringstream js(l);string s;int g;js>>s>>g;v.back().g[side].insert(g);}side++;}}return v;}
static pair<int,int> canonp(int a,int b,int&G,int&sw){pair<int,int> bst(99,99);for(int g=0;g<8;g++)for(int s=0;s<2;s++){auto p=s?make_pair(symm(b,g),symm(a,g)):make_pair(symm(a,g),symm(b,g));if(p<bst){bst=p;G=g;sw=s;}}return bst;}
static TT mapT(const TT&t,int g,int s){TT r;for(int i=0;i<4;i++)r[i]=symm(t[i],g);if(s)swap(r[0],r[2]),swap(r[1],r[3]);return r;}
static bool goT(int u,int v,int u2,int v2,u64 F){ // the rook or queen on {u,v} walks to {u2,v2} over free squares F (contains all four)
  u64 T=1ull<<u2|1ull<<v2;for(int k:{0,1}){bool ok=false;for(int s:{u,v})if((T>>s&1)||canExit(s,k,~F,F,T))ok=true;if(!ok)return false;}return true;}
static bool common(const Node&A,const Node&B){for(auto&w:WN)if(!(w.mask&~(A.C1&B.C1)))return true;return false;}
static bool tchange(const WNode&P,const TT&t,const WNode&Q,const TT&n){u64 F=P.N.C1|P.N.S,ta=1ull<<t[0]|1ull<<t[1],tb=1ull<<t[2]|1ull<<t[3],na=1ull<<n[0]|1ull<<n[1],nb=1ull<<n[2]|1ull<<n[3];if(!common(P.N,Q.N))return false;if((na|nb)&~(F|ta|tb))return false;
  if(!(na&tb)&&goT(t[0],t[1],n[0],n[1],F|ta)&&goT(t[2],t[3],n[2],n[3],(F|ta|tb)&~na))return true;
  if(!(nb&ta)&&goT(t[2],t[3],n[2],n[3],F|tb)&&goT(t[0],t[1],n[0],n[1],(F|ta|tb)&~nb))return true;return false;}
int main(int argc,char**argv){load("gc6b.txt");map<pair<int,int>,set<TT>> all,out;ifstream f("steps.txt");string l;while(getline(f,l)){istringstream is(l);int a,a2,b;TT t;is>>a>>a2>>b>>t[0]>>t[1]>>t[2]>>t[3];for(int e=0;e<2;e++){int g,s;auto p=canonp(e?a2:a,b,g,s);TT m=mapT(t,g,s);all[p].insert(m);if(!e)out[p].insert(m);}}
  {int g,s;auto p=canonp(0,56,g,s);TT m=mapT(TT{7,6,63,62},g,s);all[p].insert(m);out[p].insert(m);printf("hub class %d %d\n",p.first,p.second);}
  int nn=0,bad=0;map<pair<int,int>,vector<pair<TT,WNode>>> WNs;
  if(argc<3||atoi(argv[2])&1)for(auto&kv:all){auto p=kv.first;vector<TT> v(kv.second.begin(),kv.second.end());vector<WNode> w;for(auto&t:v)w.push_back(wnode(p.first,p.second,t));size_t n0=v.size();bool ok=false;mt19937 rng(1);u64 cap=nbr(p.first)|nbr(p.second)|1ull<<p.first|1ull<<p.second;
     for(int extra=0;extra<300&&!ok;extra++){int n=v.size();vector<vector<char>> R(n,vector<char>(n,0));for(int i=0;i<n;i++)for(int j=0;j<n;j++)R[i][j]=i==j||(w[i].ok&&w[j].ok&&tchange(w[i],v[i],w[j],v[j]));for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)R[i][j]|=R[i][k]&R[k][j];ok=true;for(size_t i=0;i<n0;i++)for(size_t j=0;j<n0;j++)ok&=R[i][j];
        if(!ok)while(true){TT t;for(int e=0;e<2;e++){int u=rng()%64,q=(rng()%4)*2,X=u%8+DX8[q],Y=u/8+DY8[q];t[2*e]=u;t[2*e+1]=((X|Y)&~7)?u:Y*8+X;}if(t[0]==t[1]||t[2]==t[3]||pc(tm_(t))<4||(tm_(t)&cap))continue;WNode x=wnode(p.first,p.second,t);if(!x.ok)continue;v.push_back(t);w.push_back(x);break;}}
     nn++;if(!ok){bad++;printf("node %c%d %c%d: %d dominoes, not all linked\n",'a'+p.first%8,p.first/8+1,'a'+p.second%8,p.second/8+1,(int)n0);}fflush(stdout);RCN.clear();}
  printf("nodes %d, not linked %d\n",nn,bad);
  if(argc<2||argc<3||atoi(argv[2])&2){auto cf=rd(argv[1]);int pairs=0,fail=0;for(size_t i=0;i<cf.size();i++){auto&c=cf[i];int g,s;auto p=canonp(c.a,c.b,g,s);RLres r0=RL(c.C0,c.A0,false);if(!r0.ok||r0.R!=c.C0||r0.amax<c.A0){printf("config %zu: C0 not reproduced\n",i);fail++;continue;}for(u64 w:c.W)if(!startWin(r0,w)){printf("config %zu window\n",i);fail++;}
     vector<pair<TT,WNode>> ts;for(auto&t:out[p]){/* back to the coordinates of c */TT m;for(int G=0;G<8;G++){bool same=true;TT q=mapT(t,G,0);(void)q;if(symm(p.first,G)==(s?c.b:c.a)&&symm(p.second,G)==(s?c.a:c.b)){m=mapT(t,G,s);break;}}ts.push_back({m,wnode(c.a,c.b,m)});}
     for(int ga:c.g[0])for(int gb:c.g[1]){pairs++;int ma=c.K[0].r[ga].sq[1],mb=c.K[1].r[gb].sq[1];u64 G=1ull<<ma|1ull<<mb;Node N=nodeEval(c.a,c.b,G,0);bool ok=N.ok;if(ok){RLres&r1=RCN.find(~(nbr(c.a)|nbr(c.b)|1ull<<c.a|1ull<<c.b|kni(c.a)|kni(c.b)|G))->second;bool w=false;for(auto&W:WN)if(!(W.mask&~c.C0)&&startWin(r0,W.mask)&&startWin(r1,W.mask))w=true;ok=w;}
        if(ok){bool t1=false;u64 st=0;for(auto&x:N.flag)st|=1ull<<x.first;u64 F=(N.C1|N.S)&~st;for(auto&t:ts)if(t.second.ok&&!(tm_(t.first)&~F)&&common(N,t.second.N)){t1=true;break;}ok=t1;}
        if(!ok){fail++;printf("config %zu (%c%d %c%d) tempo lines %d %d: %s\n",i,'a'+c.a%8,c.a/8+1,'a'+c.b%8,c.b/8+1,ga,gb,N.ok?"no tempo change/window":"region");}}
     RCN.clear();fflush(stdout);}
   printf("configurations %zu, tempo pairs %d, failures %d\n",cf.size(),pairs,fail);}}
