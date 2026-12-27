// (1) For every canonical node (pair of kings): all tempo dominoes used by steps at this node can be changed into each other.
// (2) For every configuration of classD.txt and every pair of tempo lines: region check with the two reserved squares, start window inside C0, and a change
//     to the tempo dominoes of some step that starts at this node (or, for the hub, of the schedule).
#include "exch3.hpp"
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

// usage: links4 classV1.txt nodeset.txt
// (1) every node of nodeset.txt: all listed tempo dominoes can be changed into each other (other dominoes may be used in between)
// (2) start nodes: a queen that is the tempo man of either side can be replaced by a rook (handover)
// (3) start nodes: every configuration of classV1.txt and every pair of tempo lines: region check without stuck squares, common start window, change to a listed domino
int main(int argc,char**argv){load("gc6b.txt");map<pair<int,int>,vector<TT>> nod;set<pair<int,int>> st;{ifstream f(argv[2]);string l;while(getline(f,l)){istringstream is(l);int a,b,s,n;is>>a>>b>>s>>n;if(s)st.insert({a,b});for(int i=0;i<n;i++){TT t;is>>t[0]>>t[1]>>t[2]>>t[3];nod[{a,b}].push_back(t);}}}
  int bad=0,hb=0;if(argc<4)for(auto&kv:nod){auto p=kv.first;vector<TT> v=kv.second;vector<WNode> w;for(auto&t:v)w.push_back(wnode(p.first,p.second,t));size_t n0=v.size();bool ok=false;mt19937 rng(1);u64 cap=nbr(p.first)|nbr(p.second)|1ull<<p.first|1ull<<p.second;int extra=0;
     for(;extra<400&&!ok;extra++){int n=v.size();vector<vector<char>> R(n,vector<char>(n,0));for(int i=0;i<n;i++)for(int j=0;j<n;j++)R[i][j]=i==j||(w[i].ok&&w[j].ok&&(tchange(w[i],v[i],w[j],v[j])||tchange(w[j],v[j],w[i],v[i])))/* moves are reversible */;for(int k=0;k<n;k++)for(int i=0;i<n;i++)if(R[i][k])for(int j=0;j<n;j++)R[i][j]|=R[k][j];ok=true;for(size_t i=0;i<n0;i++)for(size_t j=0;j<n0;j++)ok&=R[i][j];
        if(!ok)while(true){TT t;for(int e=0;e<2;e++){int u=rng()%64,q=(rng()%4)*2,X=u%8+DX8[q],Y=u/8+DY8[q];t[2*e]=u;t[2*e+1]=((X|Y)&~7)?u:Y*8+X;}if(t[0]==t[1]||t[2]==t[3]||pc(tm_(t))<4||(tm_(t)&cap))continue;WNode x=wnode(p.first,p.second,t);if(!x.ok)continue;v.push_back(t);w.push_back(x);break;}}
     bad+=!ok;bool h[2]={true,true};if(st.count(p))for(int e=0;e<2;e++){h[e]=false;/* tempo pair t (one of the listed ones); a rook stands on a domino inside the region, then the old tempo man is an ordinary man */
        for(size_t i=0;i<n0&&!h[e];i++)if(w[i].ok)for(int u=0;u<64&&!h[e];u++)for(int q=0;q<4&&!h[e];q+=2){int X=u%8+DX8[q],Y=u/8+DY8[q];if((X|Y)&~7)continue;int z=Y*8+X;if(!(w[i].N.C1>>u&1)||!(w[i].N.C1>>z&1))continue;TT t=v[i];t[2*e]=u;t[2*e+1]=z;WNode x=wnode(p.first,p.second,t);if(!x.ok||!common(w[i].N,x.N))continue;u64 F=x.N.C1|x.N.S;if(!(F>>v[i][2*e]&1)||!(F>>v[i][2*e+1]&1))continue;if(tchange(x,t,w[i],v[i]))h[e]=true;}
        hb+=!h[e];}
     printf("node %c%d %c%d: %d dominoes, extra %d, linked %d handover %d %d\n",'a'+p.first%8,p.first/8+1,'a'+p.second%8,p.second/8+1,(int)n0,extra-1,ok,h[0],h[1]);fflush(stdout);RCN.clear();}
  auto cf=rd(argv[1]);int pairs=0,fail=0,used=0;for(size_t i=0;i<cf.size();i++){auto&c=cf[i];int g,s;auto p=canonp(c.a,c.b,g,s);if(!st.count(p)||(c.g[0].empty()||c.g[1].empty()))continue;used++;RLres r0=RL(c.C0,c.A0,false);if(!r0.ok||r0.R!=c.C0||r0.amax<c.A0){printf("config %zu: C0 not reproduced\n",i);fail++;continue;}for(u64 w:c.W)if(!startWin(r0,w)){printf("config %zu window\n",i);fail++;}
     vector<pair<TT,WNode>> ts;for(auto&t:nod[p]){TT m{};bool f=false;for(int G=0;G<8;G++)if(symm(p.first,G)==(s?c.b:c.a)&&symm(p.second,G)==(s?c.a:c.b)){m=mapT(t,G,s);f=true;break;}if(!f){puts("map?");continue;}ts.push_back({m,wnode(c.a,c.b,m)});}
     for(int ga:c.g[0])for(int gb:c.g[1]){pairs++;int ma=c.K[0].r[ga].sq[1],mb=c.K[1].r[gb].sq[1];u64 G=1ull<<ma|1ull<<mb;Node N=nodeEval(c.a,c.b,G,0);bool ok=N.ok;const char*why="region";u64 sq=0;for(auto&x:N.flag)sq|=1ull<<x.first;if(ok){RLres&r1=RCN.find(~(nbr(c.a)|nbr(c.b)|1ull<<c.a|1ull<<c.b|kni(c.a)|kni(c.b)|G))->second;bool w=false;for(auto&W:WN)if(!(W.mask&~c.C0)&&startWin(r0,W.mask)&&startWin(r1,W.mask))w=true;ok=w;why="window";}
        if(ok){bool t1=false;u64 F=(N.C1|N.S)&~sq;/* men on stuck squares stay there until the tempo men have changed; the listed domino is used at a node without stuck squares */for(auto&t:ts)if(t.second.ok&&!t.second.stuck&&!(tm_(t.first)&~F)&&common(N,t.second.N)){t1=true;break;}
           if(!t1){/* another domino in between */mt19937 rng(5);u64 cap=nbr(c.a)|nbr(c.b)|1ull<<c.a|1ull<<c.b;for(int k=0;k<4000&&!t1;k++){TT t;for(int e=0;e<2;e++){int u=rng()%64,q=(rng()%4)*2,X=u%8+DX8[q],Y=u/8+DY8[q];t[2*e]=u;t[2*e+1]=((X|Y)&~7)?u:Y*8+X;}if(t[0]==t[1]||t[2]==t[3]||pc(tm_(t))<4||(tm_(t)&cap)||(tm_(t)&~F))continue;WNode x=wnode(c.a,c.b,t);if(!x.ok||x.stuck||!common(N,x.N))continue;for(auto&y:ts)if(y.second.ok&&(tchange(x,t,y.second,y.first)||tchange(y.second,y.first,x,t))){t1=true;break;}}}
           ok=t1;why="tempo";}
        if(!ok){fail++;printf("config %zu (%c%d %c%d) tempo lines %d %d: %s\n",i,'a'+c.a%8,c.a/8+1,'a'+c.b%8,c.b/8+1,ga,gb,why);}}
     RCN.clear();fflush(stdout);}
   printf("nodes %zu, not linked %d, no handover %d; configurations %d, tempo pairs %d, failures %d\n",nod.size(),bad,hb,used,pairs,fail);}
