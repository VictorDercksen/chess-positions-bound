// Window lemma: free 4x3 window, men with colours, STRICTLY ALTERNATING moves inside the window.
// kinds 0 R(or Q) 1 Bd 2 Bl 3 N, colour 0/1: type = 4*colour+kind.  A placement X is GOOD if (X,white to move) and (X,black to move) both lie in the
// main strongly connected component.  Output per content: total, good, flags: H (strips: > half of completions good), A (all placements good)
#include <bits/stdc++.h>
using namespace std;static int D[8][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{-1,-1},{1,-1},{-1,1}};static int KN[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
static vector<int> ry[12][8],kn[12];static const int pw[7]={1,12,144,1728,20736,248832,2985984};static int m,ty[6];static unsigned AL[4]={4095,0,0,4095};
static vector<unsigned char> f1,f2;static vector<int> q;static bool EXT=false;
template<class F>static void en(int i,unsigned occ,int id,int*p,F&f){if(i==m){f(id,p);return;}for(unsigned a=AL[ty[i]&3]&~occ;a;a&=a-1){int s=__builtin_ctz(a);p[i]=s;en(i+1,occ|1u<<s,id+s*pw[i],p,f);}}
// forward search; bit side of f[id]
static void bfs(vector<unsigned char>&f,int id0,int sd0){fill(f.begin(),f.begin()+pw[m],0);q.clear();q.push_back(id0*2+sd0);f[id0]|=1<<sd0;int p[6];while(!q.empty()){int u=q.back();q.pop_back();int id=u>>1,sd=u&1,z=id;unsigned oc=0;for(int i=0;i<m;i++){p[i]=z%12;z/=12;oc|=1u<<p[i];}
  if(EXT&&sd==0&&!(f[id]>>1&1)){f[id]|=2;q.push_back(id*2+1);}
  for(int i=0;i<m;i++)if(ty[i]>>2==sd){int s=p[i],k=ty[i]&3;auto go=[&](int t){int w=id+(t-s)*pw[i];if(!(f[w]>>(sd^1)&1)){f[w]|=1<<(sd^1);q.push_back(w*2+(sd^1));}};if(k==3){for(int t:kn[s])if(!(oc>>t&1))go(t);}else for(int d=k?4:0;d<(k?8:4);d++)for(int t:ry[s][d]){if(oc>>t&1)break;go(t);}}}}
struct Res{long T,G;bool H,A;};struct Tb{int j;string l;array<long,3> v;};static vector<Tb> TB;static vector<unsigned char> good;
static Res run(){Res r={0,0,false,false};vector<int> ids;int p[6];auto c1=[&](int id,int*){ids.push_back(id);};en(0,0,0,p,c1);r.T=ids.size();if(!r.T)return r;mt19937 g(1);bool ok=false;
  for(int tr=0;tr<6&&!ok;tr++){int x=ids[g()%ids.size()];bfs(f1,x,0);if(!(f1[x]>>1&1))continue;bfs(f2,x,1);if(!(f2[x]&1))continue;long G=0;fill(good.begin(),good.begin()+pw[m],0);
    // SCC(x,0)=F(x,0) cap rho F(rho(x,0)) ; both (x,0),(x,1) in it, so F1=F2=F. good: (X,0),(X,1) in F and rho images in F
    for(int id:ids)if(f1[id]==3){good[id]=1;G++;}if(2*G>r.T){r.G=G;ok=true;}}
  if(!ok)return r;r.A=r.G==r.T;
  unsigned X[4]={0x111,0x888,0x00F,0xF00};static int pos[4][12];for(int j=0;j<4;j++){int k=0;for(int s=0;s<12;s++)pos[j][s]=(X[j]>>s&1)?++k:0;}
  int p5[7];p5[0]=1;for(int i=1;i<7;i++)p5[i]=p5[i-1]*5;static vector<int> A[4],B[4];for(int j=0;j<4;j++){A[j].assign(p5[m],0);B[j].assign(p5[m],0);}
  auto h=[&](int id,int*p){for(int j=0;j<4;j++){int k=0;for(int i=0;i<m;i++)k+=pos[j][p[i]]*p5[i];A[j][k]++;B[j][k]+=good[id];}};en(0,0,0,p,h);
  // per strip (0 left column, 1 right column, 2 bottom row) and sub-multiset on the strip: least and largest number of good completions
  for(int j=0;j<3;j++){map<string,array<long,3>> M;for(int k=0;k<p5[m];k++)if(A[j][k]){string t(8,'0');for(int i=0,z=k;i<m;i++,z/=5)if(z%5)t[ty[i]]++;auto it=M.find(t);if(it==M.end())M[t]={A[j][k],B[j][k],B[j][k]};else{it->second[1]=min<long>(it->second[1],B[j][k]);it->second[2]=max<long>(it->second[2],B[j][k]);}}
    for(auto&t:M)TB.push_back({j,t.first,t.second});}
  return r;}
int main(int c,char**v){int m0=atoi(v[1]),m1=atoi(v[2]);for(int s=0;s<12;s++){int x=s%4,y=s/4;((x+y)&1?AL[2]:AL[1])|=1u<<s;for(int d=0;d<8;d++){int X=x+D[d][0],Y=y+D[d][1];while(X>=0&&Y>=0&&X<4&&Y<3){ry[s][d].push_back(Y*4+X);X+=D[d][0];Y+=D[d][1];}}for(auto&k:KN){int X=x+k[0],Y=y+k[1];if(X>=0&&Y>=0&&X<4&&Y<3)kn[s].push_back(Y*4+X);}}
 f1.resize(pw[m1]);f2.resize(pw[m1]);good.resize(pw[m1]);
 for(m=m0;m<=m1;m++){vector<int> n(8,0);function<void(int,int)> go=[&](int k,int left){if(k==7){n[7]=left;int w=n[0]+n[1]+n[2]+n[3];if(w==0||w==m||n[1]+n[5]>4||n[2]+n[6]>4)return;
    // symmetries: colours, reflection (dark <-> light)
    auto a=n;for(int s=1;s<4;s++){auto b=n;if(s&1)for(int i=0;i<4;i++)swap(b[i],b[i+4]);if(s&2){swap(b[1],b[2]);swap(b[5],b[6]);}a=max(a,b);}if(a!=n)return;
    int j=0;for(int i=0;i<8;i++)for(int e=0;e<n[i];e++)ty[j++]=i;TB.clear();Res r=run();for(int i=0;i<8;i++)printf("%d",n[i]);printf(" %ld %ld %zu\n",r.T,r.G,TB.size());for(auto&t:TB)printf("%d %s %ld %ld %ld\n",t.j,t.l.c_str(),t.v[0],t.v[1],t.v[2]);fflush(stdout);return;}
   for(int e=0;e<=left;e++){n[k]=e;go(k+1,left-e);}n[k]=0;};go(0,m);}}
