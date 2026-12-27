// Certificate for the node graph: cert config eps outprefix [try]   (exact integers, checked again by the Lean kernel)
#define NOMAIN
#include "exact.cpp"
#include <unordered_map>
typedef unsigned __int128 W128; typedef unsigned u32;
static string decs(W128 x){if(!x)return "0";string s;while(x){s+=char('0'+(int)(x%10));x/=10;}reverse(s.begin(),s.end());return s;}
struct Tk{int pos,col,kind;};
static vector<Tk> tk; static Cfg C; static vector<int> ord; // 58 squares, box squares first
static U waitSq=0; static vector<int> P0;
static vector<vector<int>> PL; // places after the move at level i
static vector<vector<int>> relL;
struct HopC{int tok;u32 gone,here;vector<int>path;};
static U maskOf(u32 u){U r=0;while(u){int i=__builtin_ctz(u);u&=u-1;r|=1ULL<<P0[i];}return r;}
static u32 toksOn(U s){u32 r=0;for(size_t i=0;i<P0.size();i++)if(s>>P0[i]&1)r|=1u<<i;return r;}
static void place(const vector<int>&p){P0=p;waitSq=0;for(int x:p)waitSq|=1ULL<<x;}
static U between(int a,int b){int dx=(b%8>a%8)-(b%8<a%8),dy=(b/8>a/8)-(b/8<a/8);U r=0;int s=a+dx+8*dy;while(s!=b){r|=1ULL<<s;s+=dx+8*dy;}return r;}
// abstract content for the box levels: 0 empty,1 man,2 may,3 own
struct Abs{char t[64];char c[64];char k[64];};
static bool lineOK(const Abs&A,int c,int k,int s,int dx,int dy){int x=s%8,y=s/8;for(;;){x+=dx;y+=dy;if(x<0||x>7||y<0||y>7)return true;int z=8*y+x;if(A.t[z]==0)continue;if(A.t[z]==3)return A.c[z]!=c;bool h=A.c[z]==c&&(A.k[z]==k||A.k[z]==Q);if(h)return false;if(A.t[z]==1)return true;}}
static bool can(const Abs&A,int z,int c,int k){if(A.t[z]==0)return false;if(A.t[z]==3)return A.c[z]==c&&k!=5;return A.c[z]==c&&A.k[z]==k;}
static bool calm(const Abs&A,int c,int s){for(U n=knm[s];n;n&=n-1)if(can(A,__builtin_ctzll(n),c,N))return false;int f=c?-1:1;for(int dx=-1;dx<=1;dx+=2){int x=s%8+dx,y=s/8-f;if(x>=0&&x<8&&y>=0&&y<8&&can(A,8*y+x,c,P))return false;}
 for(int dx=-1;dx<=1;dx++)for(int dy=-1;dy<=1;dy++)if(dx||dy){int x=s%8+dx,y=s/8+dy;if(x>=0&&x<8&&y>=0&&y<8&&can(A,8*y+x,c,5))return false;if(!lineOK(A,c,(dx&&dy)?B:R,s,dx,dy))return false;}return true;}
static Abs around(U filled,u32 here,u32 gone,int tok){Abs A;memset(&A,0,sizeof A);auto put=[&](int z,int t,int c,int k){A.t[z]=t;A.c[z]=c;A.k[z]=k;};
 for(size_t i=0;i<tk.size();i++){if((int)i==tok)continue;int t=here>>i&1?1:gone>>i&1?0:2;put(P0[i],t,tk[i].col,tk[i].kind);}
 put(C.tw[0],2,0,R);put(C.tw[1],2,0,R);put(C.tb[0],2,1,R);put(C.tb[1],2,1,R);for(U f=filled;f;f&=f-1){int z=__builtin_ctzll(f);put(z,3,z<32?0:1,0);}put(7,1,0,5);put(56,1,1,5);return A;}
static bool stopOK(Abs A,int z,int c,int k){A.t[z]=1;A.c[z]=c;A.k[z]=k;return calm(A,1,7)&&calm(A,0,56);}
// path of token i to t as letter k; cost: new waiting squares crossed; und = undecided squares (without t), Uo = waiting men now
static bool findPath(int i,int t,int k,U und,u32 Un,bool boxph,U filled,vector<int>&path){auto&m=tk[i];int a=m.col;U occ=maskOf(Un);U E=(und&~occ)|(1ULL<<t);E|=0;E&=~(1ULL<<P0[i]);
 Abs A;if(boxph){A=around(filled,Un&~(1u<<i),~Un,i);if(!stopOK(A,P0[i],a,m.kind))return false;}
 vector<int> pre;int x=P0[i];if(m.kind==P){int d=a?-8:8;while(true){x+=d;if(x<0||x>63||!(E>>x&1))return false;if(k==P){if(x/8==(a?0:7))return false;pre.push_back(x);if(x==t){path=pre;return true;}continue;}bool last=x/8==(a?0:7);if(boxph&&!stopOK(A,x,a,last?k:P))return false;if(k==N&&last&&((a?NB:NW)>>x&1))return false;pre.push_back(x);if(last)break;}}
 else if(m.kind!=k)return false;
 U bad=k==N?(a?NB:NW):0;if(bad>>t&1)return false;U Ek=E&~bad;
 int dist[64],pr[64];fill(dist,dist+64,1<<29);dist[x]=0;pr[x]=-1;priority_queue<pair<int,int>,vector<pair<int,int>>,greater<pair<int,int>>>pq;pq.push({0,x});
 while(!pq.empty()){auto [d,y]=pq.top();pq.pop();if(d>dist[y])continue;if(y==t)break;for(U n=att(k,y,(Ek|(k==N?0:0))|(0));n;n&=n-1){int z=__builtin_ctzll(n);U cr=(k==N?0:between(y,z))|(1ULL<<z);int c=d+1+6*__builtin_popcountll(cr&waitSq&~(1ULL<<t)&~(1ULL<<P0[i]));if(c<dist[z]){if(boxph&&!stopOK(A,z,a,k))continue;dist[z]=c;pr[z]=y;pq.push({c,z});}}}
 if(dist[t]>=1<<29)return false;path.clear();for(int y=t;y!=x;y=pr[y])path.push_back(y);for(int j=(int)pre.size()-1;j>=0;j--)path.push_back(pre[j]);reverse(path.begin(),path.end());return !path.empty();}
static u32 crossed(int i,const vector<int>&p){U c=0;int y=P0[i];bool pawn=tk[i].kind==P;(void)pawn;for(int z:p){c|=1ULL<<z;int dx=abs(z%8-y%8),dy=abs(z/8-y/8);if(dx==0||dy==0||dx==dy)c|=between(y,z);y=z;}c|=1ULL<<P0[i];return toksOn(c)&~(1u<<i);}
struct Edge{signed char g;signed char tok;short hop;u32 to;};
struct Mv{u32 gone;vector<int>path;bool used;};static vector<vector<Mv>> mvs;static vector<int> mvTok;const int NG=10;
struct Node{W128 v=0;double f=0;double dv=0;vector<Edge>e;int idx=-1;int mv=-1;};
typedef unordered_map<u32,Node> Lvl;
static vector<Lvl> lv; static vector<vector<vector<HopC>>> hops; // level, group (letter)
static int L;static int capN=4095;
static double build(double eps,bool verbose){L=ord.size();lv.assign(L+1,Lvl());hops.assign(L,vector<vector<HopC>>(NG));mvs.assign(L,vector<Mv>());mvTok.assign(L,-1);PL.assign(L+1,vector<int>());vector<U>und(L+1,0);for(int i=L-1;i>=0;i--)und[i]=und[i+1]|(1ULL<<ord[i]); // und[i]: undecided at level i
 vector<u32>M(L+1),ow(L,0);{vector<int>p;for(auto&x:tk)p.push_back(x.pos);vector<size_t> step(p.size(),0);int idx[64];fill(idx,idx+64,-1);for(int i=0;i<L;i++)idx[ord[i]]=i;place(p);M[0]=toksOn(und[0]);
  for(int i=0;i<L;i++){for(size_t j=0;j<p.size();j++)if(p[j]==ord[i])ow[i]|=1u<<j;for(size_t j=0;j<p.size();j++)if(p[j]==ord[i]&&mvTok[i]<0&&step[j]<relL[j].size()&&relL[j][step[j]]>=0&&idx[relL[j][step[j]]]>i){p[j]=relL[j][step[j]++];mvTok[i]=j;}PL[i]=p;place(p);M[i+1]=toksOn(und[i+1]);}}
 u32 full=(1u<<tk.size())-1;lv[0][full];
 U boxs=(1ULL<<6)|(1ULL<<14)|(1ULL<<15)|(1ULL<<48)|(1ULL<<49)|(1ULL<<57);
 U filled=0;
 for(int i=0;i<L;i++){int t=ord[i];bool bp=boxs>>t&1;u32 own=ow[i];U rem=und[i+1];vector<int> before;for(auto&x:tk)before.push_back(x.pos);if(i)before=PL[i-1];place(PL[i]);
  for(auto&[Un,nd]:lv[i]){
   if(Un&own){bool ok=false;int r=mvTok[i];if(r>=0&&(Un>>r&1)){for(size_t z=0;z<mvs[i].size();z++)if(!(mvs[i][z].gone&Un)){nd.mv=z;ok=true;break;}
     if(!ok&&!(Un&own&~(1u<<r))){int y=PL[i][r];U occ=0;for(size_t j=0;j<tk.size();j++)if((Un>>j&1)&&(int)j!=r)occ|=1ULL<<P0[j];if(!(occ>>y&1)){place(before);vector<int>p;u32 g=0;if(findPath(r,y,tk[r].kind,rem&~(1ULL<<y),Un&~(1u<<r),false,0,p)){g=crossed(r,p)|0;ok=true;}place(PL[i]);if(ok){for(size_t j=0;j<tk.size();j++)if((int)j!=r&&(before[j]==y))g|=1u<<j;nd.mv=mvs[i].size();mvs[i].push_back({g,p,false});}}}}
    if(!ok){u32 to=(Un&~own)&M[i+1];nd.e.push_back({-1,-1,-1,to});lv[i+1][to];continue;}}
   if(!bp){nd.e.push_back({-1,-1,-1,Un&M[i+1]});lv[i+1][Un&M[i+1]];}
   for(int a=0;a<2;a++){if(bp&&a!=(t<32?0:1))continue;
    // originals by kind, pawns in order
    for(int k=0;k<5;k++){int g=a*5+k;if(bp&&k==P)continue;if(a==1&&k==R&&(t+C.tw[0]==63||t+C.tw[1]==63))continue;vector<int> cand;bool pw=false;for(size_t j=0;j<tk.size();j++)if(tk[j].col==a&&(Un>>j&1)&&(rem>>P0[j]&1)&&(tk[j].kind==k||(tk[j].kind==P)))cand.push_back(j);
     set<int> kinds;for(int j:cand){bool isp=tk[j].kind==P;if(kinds.count(isp))continue;if(isp&&pw)continue;
      // known hop?
      int h=-1;for(size_t z=0;z<hops[i][g].size();z++){auto&H=hops[i][g][z];if(H.tok==j&&!(H.gone&Un)&&(H.here&~Un)==0){h=z;break;}}
      if(h<0){vector<int>p;if(!findPath(j,t,k,rem,Un,bp,filled,p))continue;HopC H{j,crossed(j,p),0,p};
       if(bp){ // king tests with as little knowledge as possible
        auto test=[&](u32 here,u32 gone){Abs A=around(filled,here,gone,j);if(!stopOK(A,P0[j],a,tk[j].kind))return false;int kd=tk[j].kind;for(int z:p){if(kd==P&&z/8==(a?0:7))kd=k;if(!stopOK(A,z,a,kd))return false;}return true;};
        u32 here=Un&~(1u<<j),gone=~Un&full;if(!test(here,gone)){fprintf(stderr,"?");continue;}
        for(size_t b=0;b<tk.size();b++){if(here>>b&1&&test(here&~(1u<<b),gone))here&=~(1u<<b);if((gone>>b&1)&&!(H.gone>>b&1)&&test(here,gone&~(1u<<b)))gone&=~(1u<<b);}
        H.here=here;H.gone|=gone;}
       if(hops[i][g].size()>=600)continue;h=hops[i][g].size();hops[i][g].push_back(H);}
      kinds.insert(isp);u32 to=(Un^(1u<<j))&M[i+1];nd.e.push_back({(signed char)g,(signed char)j,(short)h,to});lv[i+1][to];}}}}
  if(bp)filled|=1ULL<<t;}
 // values, forward weights, pruning
 auto values=[&](){for(auto&[u,n]:lv[L]){n.v=8;n.dv=8;}for(int i=L-1;i>=0;i--)for(auto&[u,n]:lv[i]){W128 best[NG+1];for(int g=0;g<=NG;g++)best[g]=0;for(auto&e:n.e){auto it=lv[i+1].find(e.to);if(it==lv[i+1].end())continue;if(it->second.v>best[e.g+1]){best[e.g+1]=it->second.v;}}n.v=0;for(int g=0;g<=NG;g++)n.v+=best[g];n.dv=(double)n.v;}};
 auto bestEdge=[&](int i,Node&n){vector<Edge>o;for(int g=-1;g<NG;g++){const Edge*b=0;W128 bv=0;for(auto&e:n.e)if(e.g==g){auto it=lv[i+1].find(e.to);if(it!=lv[i+1].end()&&it->second.v>bv){bv=it->second.v;b=&e;}}if(b)o.push_back(*b);}n.e=o;};
 values();double tot=lv[0][full].dv;if(verbose){fprintf(stderr,"all states: %.4e, nodes",tot);size_t s=0;for(auto&l:lv)s+=l.size();fprintf(stderr," %zu\n",s);}
 if(eps<=0)return tot;
 lv[0][full].f=1;for(int i=0;i<L;i++)for(auto&[u,n]:lv[i]){bestEdge(i,n);for(auto&e:n.e)lv[i+1][e.to].f+=n.f;}
 for(int i=0;i<=L;i++)for(auto it=lv[i].begin();it!=lv[i].end();){if(it->second.f*it->second.dv<eps*tot)it=lv[i].erase(it);else ++it;}
 for(int i=0;i<=L;i++)if((int)lv[i].size()>capN){vector<pair<double,u32>>o;for(auto&[u,n]:lv[i])o.push_back({n.f*n.dv,u});sort(o.rbegin(),o.rend());for(size_t z=capN;z<o.size();z++)lv[i].erase(o[z].second);}
 // cap the number of hops per letter at 63: keep the heaviest, try to reuse
 values();for(int i=0;i<L;i++){static double wt[NG][600];memset(wt,0,sizeof wt);for(auto&[u,n]:lv[i])for(auto&e:n.e){auto it=lv[i+1].find(e.to);if(e.g>=0&&it!=lv[i+1].end())wt[e.g][e.hop]+=n.f*it->second.dv;}
  vector<vector<int>> order(NG);for(int g=0;g<NG;g++){vector<int>o(hops[i][g].size());iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int x,int y){return wt[g][x]>wt[g][y];});order[g]=o;}
  // greedy: move edges to the first hop in the order that fits
  static double w2[NG][600];memset(w2,0,sizeof w2);for(auto&[u,n]:lv[i])for(auto&e:n.e)if(e.g>=0){for(int h:order[e.g]){auto&H=hops[i][e.g][h];if(H.tok==e.tok&&!(H.gone&u)&&(H.here&~u)==0){e.hop=h;break;}}auto it=lv[i+1].find(e.to);if(it!=lv[i+1].end())w2[e.g][e.hop]+=n.f*it->second.dv;}
  for(int g=0;g<NG;g++){vector<int>o;for(size_t h=0;h<hops[i][g].size();h++)if(w2[g][h]>0)o.push_back(h);sort(o.begin(),o.end(),[&](int x,int y){return w2[g][x]>w2[g][y];});double drop=0;while(o.size()>63||(!o.empty()&&w2[g][o.back()]<eps*tot*2)){drop+=w2[g][o.back()];o.pop_back();}vector<int>nw(hops[i][g].size(),-1);vector<HopC>nh;for(size_t z=0;z<o.size();z++){nw[o[z]]=z;nh.push_back(hops[i][g][o[z]]);}hops[i][g]=nh;for(auto&[u,n]:lv[i])for(auto&e:n.e)if(e.g==g)e.hop=nw[e.hop];}
  for(auto&[u,n]:lv[i]){vector<Edge>o;for(auto&e:n.e)if((e.g<0||e.hop>=0)&&lv[i+1].count(e.to))o.push_back(e);n.e=o;}}
 values();for(auto&[u,n]:lv[0])n.f=1;for(int i=1;i<=L;i++)for(auto&[u,n]:lv[i])n.f=0;for(int i=0;i<L;i++)for(auto&[u,n]:lv[i]){bestEdge(i,n);if(n.f>0)for(auto&e:n.e)lv[i+1][e.to].f+=n.f;}
 for(int i=0;i<=L;i++)for(auto it=lv[i].begin();it!=lv[i].end();){if(it->second.f==0||it->second.v==0)it=lv[i].erase(it);else ++it;}
 for(int i=0;i<L;i++)for(auto&[u,n]:lv[i])if(n.mv>=0)mvs[i][n.mv].used=true;
 return lv[0][full].dv;}
static void setup(const Cfg&c){C=c;tk.clear();vector<int>p;relL.clear();for(auto&s:srcs(c)){tk.push_back({s.pos,s.col,s.kind});p.push_back(s.pos);{vector<int>v;if(s.kind!=P&&!c.rel.empty()){auto&u=c.rel[s.chain-2];int per=u.size()/c.opos[s.chain-2].size();for(int z=0;z<per;z++)v.push_back(u[s.idx*per+z]);}relL.push_back(v);}}place(p);}
#ifndef NOCMAIN
int main(int ac,char**av){for(int s=0;s<64;s++)for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++)if(abs(a*b)==2){int x=s%8+a,y=s/8+b;if(x>=0&&x<8&&y>=0&&y<8)knm[s]|=1ULL<<(8*y+x);}
 Cfg c=readc(av[1]);double eps=atof(av[2]);{ifstream f(av[1]);string l,bl;D bb=0;while(getline(f,l)){D v=atof(l.c_str());if(v>bb){bb=v;bl=l;}}size_t p=bl.find("rel");if(p!=string::npos){istringstream g(bl.substr(p+3));vector<int>v;int x;while(g>>x)v.push_back(x);int nm=0;for(auto&u:c.opos)nm+=u.size();int per=v.size()/nm,z=0;for(auto&u:c.opos){vector<int>w;for(size_t e=0;e<u.size()*per;e++)w.push_back(v[z++]);c.rel.push_back(w);}}}setup(c);if(ac>5)capN=atoi(av[5]);
 {Abs A=around(0,~0u,0,-1);printf("base safe: %d %d\n",calm(A,1,7),calm(A,0,56));}
 vector<int> given;{ifstream f(av[1]);string l,bl;D bb=0;while(getline(f,l)){D v=atof(l.c_str());if(v>bb){bb=v;bl=l;}}size_t p=bl.find("box");if(p!=string::npos){istringstream g(bl.substr(p+3));int x;while(g>>x)given.push_back(x);}}
 // order of the box squares: look only at the box levels, weight = number of ways times a rough value
 int wp[3]={6,14,15},bp[3]={48,49,57};double best=-1;vector<int>bo;vector<int>rest=c.order;
 extern double boxcount();if(!given.empty()){ord=given;ord.insert(ord.end(),rest.begin(),rest.end());best=boxcount();bo=given;}else{sort(wp,wp+3);do{sort(bp,bp+3);do{for(int m=0;m<20;m++){vector<int>o;int i=0,j=0;bool ok=true;for(int z=0;z<6;z++){bool w;static const int pat[20]={0b000111,0b001011,0b001101,0b001110,0b010011,0b010101,0b010110,0b011001,0b011010,0b011100,0b100011,0b100101,0b100110,0b101001,0b101010,0b101100,0b110001,0b110010,0b110100,0b111000};w=pat[m]>>z&1;if(w){if(i<3)o.push_back(wp[i++]);else ok=false;}else{if(j<3)o.push_back(bp[j++]);else ok=false;}}if(!ok)continue;
   ord=o; // only six levels; add the waiting squares as undecided by putting them behind
   vector<int> full=o;full.insert(full.end(),rest.begin(),rest.end());ord=full;
   // cheap version: count nodes after level 6 by a truncated build
   {int keep=L;(void)keep;}
   extern double boxcount();double v=boxcount();if(v>best){best=v;bo=o;}}}while(next_permutation(bp,bp+3));}while(next_permutation(wp,wp+3));}
 printf("best box order:");for(int x:bo)printf(" %d",x);printf(" ways %.0f\n",best);
 ord=bo;ord.insert(ord.end(),rest.begin(),rest.end());double v=build(eps,true);size_t nn=0,ne=0,nh=0,ns=0,mx=0;for(auto&l:lv){nn+=l.size();mx=max(mx,l.size());for(auto&[u,n]:l)ne+=n.e.size();}for(auto&l:hops)for(auto&g:l){nh+=g.size();for(auto&h:g)ns+=h.path.size();}
 printf("value %.4e = %s nodes %zu (max %zu) edges %zu hops %zu steps %zu\n",v,decs(lv[0].begin()->second.v).c_str(),nn,mx,ne,nh,ns);
 if(ac>3&&av[3][0]){ // write the Lean files: prefix, number of files
  string dir=av[3];static const char*KN[]={"knight","bishop","rook","queen","pawn"};static const char*CN[]={"white","black"};
  vector<int> kv;vector<vector<u32>> key(L+1);for(int i=0;i<=L;i++){for(auto&[u,n]:lv[i])key[i].push_back(u);sort(key[i].begin(),key[i].end());for(size_t z=0;z<key[i].size();z++)lv[i][key[i][z]].idx=z;}
  auto hex=[](const vector<bool>&bits){string h;size_t n=(bits.size()+5)/6;while(n>0){int d=0;for(int k=0;k<6;k++){size_t p=6*(n-1)+k;if(p<bits.size()&&bits[p])d|=1<<k;}h+="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz+-"[d];n--;}size_t p=h.find_first_not_of('0');return "b64% \""+(p==string::npos?string("0"):h.substr(p))+"\"";};
  {FILE*f=fopen((dir+"/LowData.lean").c_str(),"w");fprintf(f,"import ChessBound.LowFast\nimport ChessBound.LowLit\n\n/-! The waiting men, the tempo rooks and the order of the squares. -/\n\nnamespace Chess.Low\n\ndef T : Tmp := ⟨%d, %d, %d, %d⟩\n\n",c.tw[0],c.tw[1],c.tb[0],c.tb[1]);
   vector<int>p;for(auto&x:tk)p.push_back(x.pos);kv.assign(L+1,0);int nv=0;string ks;for(int i=-1;i<L;i++){if(i>=0){bool ch=PL[i]!=p;if(!ch){kv[i+1]=nv;continue;}nv++;p=PL[i];kv[i+1]=nv;}
     fprintf(f,"%sdef K%d : List Tok := [",i<0?"":"\n\n",nv);for(size_t i2=0;i2<tk.size();i2++)fprintf(f,"%s\n  ⟨%zu, %d, ⟨.%s, .%s⟩⟩",i2?",":"",i2,p[i2],CN[tk[i2].col],KN[tk[i2].kind]);fprintf(f,"]");ks+="theorem K"+to_string(nv)+"_ok : toksOK T K"+to_string(nv)+" = true := by decide +kernel\n";}
   fprintf(f,"\n\ndef l%d : List Sq := []\n",L);for(int i=L-1;i>=0;i--)fprintf(f,"def l%d : List Sq := %d :: l%d\n",i,ord[i],i+1);
   fprintf(f,"\ntheorem T_ok : T.ok = true := by decide +kernel\n%s\nend Chess.Low\n",ks.c_str());fclose(f);}
  // group the levels into files with similar work
  int nf=atoi(av[4]);size_t per=0;for(auto&l:lv)for(auto&[u,n]:l)per+=n.e.size();per=per/nf+1;int fi=0;size_t acc=0;FILE*f=0;string prev="LowData";
  auto open=[&](){char nm[32];sprintf(nm,"LowG%d",fi);f=fopen((dir+"/"+nm+".lean").c_str(),"w");fprintf(f,"import ChessBound.%s\n\n/-! Levels of the decision graph (generated). The kernel checks the paths and the numbers. -/\n\nset_option Elab.async false\n\nnamespace Chess.Low\n",prev.c_str());prev=nm;fi++;acc=0;};
  open();fprintf(f,"\ndef V%d : Nat := 8 <<< 32\n\ntheorem r%d : Right Safe T K%d l%d V%d := right_end T_ok\n",L,L,kv[L],L,L);
  for(int i=L-1;i>=0;i--){if(acc>=per){fprintf(f,"\nend Chess.Low\n");fclose(f);open();}
   vector<int> gs;for(int g=0;g<NG;g++)if(!hops[i][g].empty())gs.push_back(g);
   u32 M=0,own=0;{U u=0;for(int z=i+1;z<L;z++)u|=1ULL<<ord[z];vector<int>bf;for(auto&x:tk)bf.push_back(x.pos);if(i)bf=PL[i-1];for(size_t j=0;j<bf.size();j++)if(bf[j]==ord[i])own|=1u<<j;place(PL[i]);M=toksOn(u);}
   fprintf(f,"\ndef g%d : List (Piece × List Hop) := [",i);for(size_t a=0;a<gs.size();a++){int g=gs[a];fprintf(f,"%s\n  (⟨.%s, .%s⟩, [",a?",":"",CN[g/5],KN[g%5]);for(size_t h=0;h<hops[i][g].size();h++){auto&H=hops[i][g][h];fprintf(f,"%s⟨%d, %u, %u, [",h?",\n    ":"",H.tok,H.gone,H.here);for(size_t z=0;z<H.path.size();z++)fprintf(f,"%s%d",z?", ":"",H.path[z]);fprintf(f,"]⟩");}fprintf(f,"])");}fprintf(f,"]\n");
   int n=key[i].size(),we=12+18*gs.size();vector<bool>V(144*n),E((size_t)we*n);auto put=[&](vector<bool>&B,size_t at,W128 x,int w){for(int k=0;k<w;k++)B[at+k]=(x>>k)&1;};
   for(int z=0;z<n;z++){auto&nd=lv[i][key[i][z]];put(V,144*(size_t)z,key[i][z],32);put(V,144*(size_t)z+32,nd.v,112);acc+=nd.e.size();for(auto&e:nd.e){int ix=lv[i+1][e.to].idx;if(e.g<0)put(E,(size_t)we*z,ix,12);else{size_t a=find(gs.begin(),gs.end(),e.g)-gs.begin();put(E,(size_t)we*z+12+18*a,(e.hop+1)|((W128)ix<<6),18);}}}
   if(i==0)fprintf(f,"\ndef V0 : Nat := %u + %s <<< 32\n",key[0][0],decs(lv[0][key[0][0]].v).c_str());else fprintf(f,"\ndef V%d : Nat :=\n  %s\n",i,hex(V).c_str());
   fprintf(f,"\ndef E%d : Nat :=\n  %s\n",i,hex(E).c_str());
   if(i>=6){int k1=kv[i],k2=kv[i+1];if(k1==k2)fprintf(f,"\ntheorem r%d : Right Safe T K%d l%d V%d :=\n  level_fast T_ok K%d_ok (gs := g%d) (M := %u) (ow := %u) (n := %d) (E := E%d) (by decide +kernel)\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r%d\n",i,k1,i,i,k1,i,M,own,n,i,i+1);
    else{int q=mvTok[i];fprintf(f,"\ndef m%d : List Hop := [",i);bool fst=true;string rl="[";for(auto&m:mvs[i])if(m.used){fprintf(f,"%s⟨%d, %u, 0, [",fst?"":",\n  ",q,m.gone);for(size_t z=0;z<m.path.size();z++)fprintf(f,"%s%d",z?", ":"",m.path[z]);fprintf(f,"]⟩");rl+=(fst?"":", ")+to_string(m.gone|1u<<q);fst=false;}rl+="]";fprintf(f,"]\n");
     fprintf(f,"\ntheorem r%d : Right Safe T K%d l%d V%d :=\n  level_move T_ok (K := K%d) (K' := K%d) (r := %d) (y := %d) (by decide +kernel) K%d_ok K%d_ok (gs := g%d)\n    (mv := m%d) (rl := %s) (M := %u) (ow := %u) (n := %d) (E := E%d) (by decide +kernel) (by decide +kernel)\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r%d\n",i,k1,i,i,k1,k2,q,PL[i][q],k1,k2,i,i,rl.c_str(),M,own,n,i,i+1);}}
   else{string F="[";for(int z=i-1;z>=0;z--)F+=to_string(ord[z])+(z?", ":"");F+="]";if(i==5){string F6="[";for(int z=5;z>=0;z--)F6+=to_string(ord[z])+(z?", ":"");F6+="]";fprintf(f,"\ntheorem r6' : Right (Box %s) T K0 l6 V6 :=\n  fun p b h => r6 p b (box_safe K0_ok (by decide +kernel) h)\n",F6.c_str());}
    fprintf(f,"\ntheorem r%d : Right (Box %s) T K0 l%d V%d :=\n  level_box T_ok K0_ok (gs := g%d) (M := %u) (ow := %u) (n := %d) (E := E%d) (by decide +kernel)\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r%d%s\n",i,F.c_str(),i,i,i,M,own,n,i,i+1,i==5?"'":"");}
  }
  fprintf(f,"\nend Chess.Low\n");fclose(f);printf("files %d last %s\n",fi,prev.c_str());}
}
#endif
// number of (box word) ways after the six box levels
double boxcount(){vector<int> keep=ord;L=6;lv.assign(7,Lvl());U und=0;for(int s:keep)und|=1ULL<<s;u32 full=(1u<<tk.size())-1;map<u32,double>cur;cur[full]=1;U filled=0;for(int i=0;i<6;i++){int t=keep[i];und&=~(1ULL<<t);int a=t<32?0:1;map<u32,double>nx;for(auto&[Un,f]:cur)for(int k=0;k<4;k++)for(size_t j=0;j<tk.size();j++)if(tk[j].col==a&&(Un>>j&1)&&tk[j].kind==k){vector<int>p;if(findPath(j,t,k,und,Un,true,filled,p)){nx[Un^(1u<<j)]+=f;break;}}cur=nx;filled|=1ULL<<t;if(cur.empty())return 0;}double r=0;for(auto&[u,f]:cur)r+=f;return r;}
