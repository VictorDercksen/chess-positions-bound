// finite checks behind the capacity lemma (parking).  usage: pk cap
#include <bits/stdc++.h>
using namespace std;typedef array<int,8> T8;static int sz(const T8&t){int s=0;for(int x:t)s+=x;return s;}
struct Ct{T8 t;map<T8,array<long,3>> s[3];long T,G;};static vector<Ct> Cn;static map<T8,int> ix;static int cap;
static T8 rd(const string&k){T8 n;for(int j=0;j<8;j++)n[j]=k[j]-'0';return n;}static T8 sy(T8 b,int s){if(s&1)for(int q=0;q<4;q++)swap(b[q],b[q+4]);if(s&2){swap(b[1],b[2]);swap(b[5],b[6]);}return b;}
static bool fits(const T8&t,int d,int l){return t[1]+t[5]<=d&&t[2]+t[6]<=l&&sz(t)<=d+l;}static T8 add(T8 a,const T8&b,int f=1){for(int i=0;i<8;i++)a[i]+=f*b[i];return a;}static bool ge0(const T8&a){for(int x:a)if(x<0)return false;return true;}
static int cd_,cl_;static bool capok(const T8&a){return a[1]+a[5]<=cd_&&a[2]+a[6]<=cl_;}static string st(const T8&a){string s;for(int x:a)s+=char('0'+x);return s;}
static const char*NM[8]={"wO","wD","wL","wN","bO","bD","bL","bN"};static int D[2]={2,1},Lt[2]={1,2};static vector<T8> sub;
static bool good(int c,int j,const T8&L,int n,const T8&A,bool mn){auto a=Cn[c].s[j].find(L);auto b=Cn[n].s[j].find(A);if(a==Cn[c].s[j].end()||b==Cn[n].s[j].end())return false;auto&p=a->second;auto&r=b->second;return (__int128)p[mn?1:2]*r[0]+(__int128)r[1]*p[0]>(__int128)p[0]*r[0];}
static int id(const T8&t){auto i=ix.find(t);return i==ix.end()?-1:i->second;}

struct Tab{vector<Ct> C;map<T8,int> ix;};static void load(const char*fn,bool colsym,Tab&t){ifstream f(fn);string k;long T,G;int q;while(f>>k>>T>>G>>q){Ct x;x.t=rd(k);x.T=T;x.G=G;for(int i=0;i<q;i++){int j;string l;array<long,3> a;f>>j>>l>>a[0]>>a[1]>>a[2];x.s[j][rd(l)]=a;}if(!G)continue;for(int s=0;s<4;s++){if((s&1)&&!colsym)continue;Ct y;y.t=sy(x.t,s);y.T=T;y.G=G;if(t.ix.count(y.t)||!capok(y.t))continue;for(int j=0;j<3;j++)for(auto&e:x.s[j])y.s[(s&2)&&j<2?1-j:j][sy(e.first,s)]=e.second;t.ix[y.t]=t.C.size();t.C.push_back(y);}}}
static vector<char> closure(Tab&t,const T8&B){int n=t.C.size();vector<char> in(n);for(int i=0;i<n;i++)in[i]=ge0(add(t.C[i].t,B,-1));bool ch=true;Cn=t.C;ix=t.ix;while(ch){ch=false;for(int i=0;i<n;i++)if(in[i]){Ct&C=Cn[i];bool ok=true;for(int j=0;j<2&&ok;j++)for(auto&A:sub){if(!fits(A,D[j],Lt[j])||!capok(add(C.t,A)))continue;bool have=false;for(auto&e:C.s[j]){T8 r=add(C.t,e.first,-1);if(!ge0(add(r,B,-1)))continue;int m=id(add(r,A));if(m<0||!in[m]||!good(i,j,e.first,m,A,false))continue;have=true;break;}if(!have){ok=false;break;}}if(!ok){in[i]=0;ch=true;}}}return in;}
int main(int c,char**v){cd_=atoi(v[1]);cl_=atoi(v[2]);cap=max(cd_,cl_);function<void(T8&,int,int)> g=[&](T8&t,int k,int left){if(k==8){sub.push_back(t);return;}for(int e=0;e<=left;e++){t[k]=e;g(t,k+1,left-e);}t[k]=0;};T8 z{};g(z,0,3);Tab N,X;load("wt.txt",true,N);load("wtx.txt",false,X);printf("alternating table %zu, outside tempo table %zu contents\n",N.C.size(),X.C.size());
 map<pair<int,int>,vector<char>> FB;for(int a=0;a<4;a++)for(int b=4;b<8;b++){T8 B{};B[a]++;B[b]++;FB[{a,b}]=closure(N,B);}
 for(int y=4;y<8;y++){T8 B{};B[y]++;auto F=closure(X,B);int k=0,t=0;for(size_t i=0;i<X.C.size();i++)if(X.C[i].t[y]){t++;k+=F[i];}
   // set S of contents (in F) from which the player reaches a content that lies in F_beta(w',y) for a white man w' in it, whatever stands on the strips; here: contents with a white man
   int n=X.C.size();vector<char> S(n,0);int w=0,w0=0;auto pairok=[&](const T8&q){auto it=N.ix.find(q);if(it==N.ix.end())return false;for(int a=0;a<4;a++)if(q[a]&&FB[{a,y}][it->second])return true;return false;};
   for(int i=0;i<n;i++)if(F[i]){const T8&q=X.C[i].t;if(q[0]+q[1]+q[2]+q[3]){w++;if(pairok(q))S[i]=1,w0++;}}
   Cn=X.C;ix=X.ix;bool ch=true;while(ch){ch=false;for(int i=0;i<n;i++)if(F[i]&&!S[i]&&X.C[i].t[0]+X.C[i].t[1]+X.C[i].t[2]+X.C[i].t[3]){bool ok=true;// both strip types may be the only exits: demand success on each type
        for(int j=0;j<2&&ok;j++)for(auto&A:sub){if(!fits(A,D[j],Lt[j])||!capok(add(Cn[i].t,A)))continue;bool have=false;for(auto&e:Cn[i].s[j]){T8 r=add(Cn[i].t,e.first,-1);if(!ge0(add(r,B,-1)))continue;int m=id(add(r,A));if(m<0||!S[m]||!good(i,j,e.first,m,A,false))continue;have=true;break;}if(!have){ok=false;break;}}
        if(ok){S[i]=1;ch=true;}}}
   int s=0;string ex;for(int i=0;i<n;i++){s+=S[i];if(F[i]&&!S[i]&&X.C[i].t[0]+X.C[i].t[1]+X.C[i].t[2]+X.C[i].t[3]&&ex.size()<100)ex+=" "+st(X.C[i].t);}printf("%s: family %d of %d, self %d; with a white man %d, at once a pair %d, after moves %d; not:%s\n",NM[y],k,t,(int)F[X.ix[B]],w,w0,s,ex.c_str());}}
