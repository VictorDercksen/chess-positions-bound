// finite checks behind the capacity lemma (parking).  usage: pk cap
#include <bits/stdc++.h>
using namespace std;typedef array<int,8> T8;static int sz(const T8&t){int s=0;for(int x:t)s+=x;return s;}
struct Ct{T8 t;map<T8,array<long,3>> s[3];long T,G;};static vector<Ct> Cn;static map<T8,int> ix;static int cap;
static T8 rd(const string&k){T8 n;for(int j=0;j<8;j++)n[j]=k[j]-'0';return n;}static T8 sy(T8 b,int s){if(s&1)for(int q=0;q<4;q++)swap(b[q],b[q+4]);if(s&2){swap(b[1],b[2]);swap(b[5],b[6]);}return b;}
static bool fits(const T8&t,int d,int l){return t[1]+t[5]<=d&&t[2]+t[6]<=l&&sz(t)<=d+l;}static T8 add(T8 a,const T8&b,int f=1){for(int i=0;i<8;i++)a[i]+=f*b[i];return a;}static bool ge0(const T8&a){for(int x:a)if(x<0)return false;return true;}
static bool capok(const T8&a){return a[1]+a[5]<=cap&&a[2]+a[6]<=cap;}static string st(const T8&a){string s;for(int x:a)s+=char('0'+x);return s;}
static const char*NM[8]={"wO","wD","wL","wN","bO","bD","bL","bN"};static int D[2]={2,1},Lt[2]={1,2};static vector<T8> sub;
static bool good(int c,int j,const T8&L,int n,const T8&A,bool mn){auto a=Cn[c].s[j].find(L);auto b=Cn[n].s[j].find(A);if(a==Cn[c].s[j].end()||b==Cn[n].s[j].end())return false;auto&p=a->second;auto&r=b->second;return (__int128)p[mn?1:2]*r[0]+(__int128)r[1]*p[0]>(__int128)p[0]*r[0];}
static int id(const T8&t){auto i=ix.find(t);return i==ix.end()?-1:i->second;}
int main(int c,char**v){cap=atoi(v[1]);ifstream f("wt.txt");string k;long T,G;int q;while(f>>k>>T>>G>>q){Ct x;x.t=rd(k);x.T=T;x.G=G;for(int i=0;i<q;i++){int j;string l;array<long,3> a;f>>j>>l>>a[0]>>a[1]>>a[2];x.s[j][rd(l)]=a;}if(!G)continue;for(int s=0;s<4;s++){Ct y;y.t=sy(x.t,s);y.T=T;y.G=G;if(ix.count(y.t)||!capok(y.t))continue;for(int j=0;j<3;j++)for(auto&e:x.s[j])y.s[(s&2)&&j<2?1-j:j][sy(e.first,s)]=e.second;ix[y.t]=Cn.size();Cn.push_back(y);}}
 int n=Cn.size();function<void(T8&,int,int)> g=[&](T8&t,int k,int left){if(k==8){sub.push_back(t);return;}for(int e=0;e<=left;e++){t[k]=e;g(t,k+1,left-e);}t[k]=0;};T8 z{};g(z,0,3);
 for(int a=0;a<4;a++)for(int b=4;b<8;b++){if(a==3&&b==7)continue;T8 B{};B[a]++;B[b]++;
  auto clos=[&](vector<char> in,int chi,int x){// chi: -1 none, 0 dark-suited, 1 light-suited extra man; x: reserved third type or -1
    auto prop=[&](const T8&t){T8 o=add(t,B,-1);if(!ge0(o))return false;if(chi<0)return true;int s=sz(o)-(chi==0?o[2]+o[6]:o[1]+o[5]);if(x>=0&&o[x]>0){bool sx=!(chi==0?(x==2||x==6):(x==1||x==5));s-=sx;}return s>0;};
    for(int i=0;i<n;i++)in[i]=in[i]&&prop(Cn[i].t);bool ch=true;while(ch){ch=false;for(int i=0;i<n;i++)if(in[i]){Ct&C=Cn[i];bool ok=true;for(int j=0;j<2&&ok;j++)for(auto&A:sub){if(!fits(A,D[j],Lt[j])||!capok(add(C.t,A)))continue;bool have=false;for(auto&e:C.s[j]){T8 r=add(C.t,e.first,-1);if(!ge0(add(r,B,-1)))continue;int m=id(add(r,A));if(m<0||!in[m]||!good(i,j,e.first,m,A,false))continue;have=true;break;}if(!have){ok=false;break;}}if(!ok){in[i]=0;ch=true;}}}return in;};
  vector<char> all(n,1),F=clos(all,-1,-1);int tot=0,k0=0;for(int i=0;i<n;i++){if(ge0(add(Cn[i].t,B,-1)))tot++;k0+=F[i];}printf("%s%s Fam %d/%d;",NM[a],NM[b],k0,tot);
  // which contents are outside
  for(int x=-1;x<8;x++){long pf=0,pt=0;string ex;int lost=0,have=0;vector<char> FF[2];for(int chi=0;chi<2;chi++){FF[chi]=clos(F,chi,x);for(int i=0;i<n;i++)if(F[i]){T8 o=add(Cn[i].t,B,-1);int s=sz(o)-(chi==0?o[2]+o[6]:o[1]+o[5]);if(x>=0&&o[x]>0&&!(chi==0?(x==2||x==6):(x==1||x==5)))s--;if(s>0){have++;if(!FF[chi][i])lost++;}}}
   // PK
   for(int j=0;j<2;j++)for(int td=0;td<=D[j];td++)for(int tl=0;tl<=Lt[j];tl++)if(td+tl)for(auto&Tp:sub){if(!fits(Tp,td,tl)||sz(Tp)>=td+tl)continue;for(auto&AZ:sub){if(!fits(AZ,D[j]-td,Lt[j]-tl))continue;T8 A=add(Tp,AZ);
      for(int i=0;i<n;i++)if(F[i]&&capok(add(Cn[i].t,A))){Ct&C=Cn[i];T8 O=add(C.t,B,-1);bool xin=x>=0&&O[x]>0;if(x>=0&&!xin)continue;T8 Of=O;if(xin)Of[x]--;for(int chi=0;chi<2;chi++){// a free man suited to an empty square of colour chi of T (after rearranging T')
          bool any=false;for(int e=0;e<8;e++)if(Of[e]){T8 q=Tp;q[e]++;if(fits(q,td,tl))any=true;}if(!any||chi)continue;
          pt++;bool ok=false;for(auto&e:C.s[j]){T8 r=add(C.t,e.first,-1);if(!ge0(add(r,B,-1)))continue;if(xin&&r[x]-B[x]<1)continue;int m=id(add(r,A));if(m<0||!F[m]||!good(i,j,e.first,m,A,false))continue;Ct&N=Cn[m];T8 No=add(N.t,B,-1);if(xin)No[x]--;
             for(auto&u:N.s[j]){const T8&L2=u.first;if(!ge0(add(No,L2,-1)))continue;int d=L2[1]+L2[5],l=L2[2]+L2[6],fl=sz(L2)-d-l;// can |T'|+1 squares of T be filled by men of L2
                 int fill=min(d,td)+min(l,tl);fill+=min(fl,td+tl-fill);if(fill<sz(Tp)+1)continue;int m2=id(add(add(N.t,L2,-1),e.first));if(m2<0||!F[m2]||!good(m,j,L2,m2,e.first,true))continue;ok=true;break;}
             if(ok)break;}
          if(!ok){pf++;if(ex.size()<60)ex+=" "+st(C.t)+"/"+to_string(td)+to_string(tl)+"/"+st(Tp)+"/"+st(AZ);}}}}}
   printf(" x=%s: FS lost %d of %d, PK fail %ld of %ld%s;",x<0?"-":NM[x],lost,have,pf,pt,ex.c_str());}
  puts("");fflush(stdout);}}
