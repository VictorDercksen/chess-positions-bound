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

// several round trips w_i -> w_k -> w_i with known men only.  state at w_i: content c, men on T and on Z.  goal: x (its type) not on T, |T| not smaller than |T'-x|
static bool trips(const T8&c0,const T8&T0,const T8&Z0,int j,int td,int tl,int x,const T8&B,const vector<char>&F){typedef array<T8,3> S;set<S> seen;vector<S> q={{c0,T0,Z0}};seen.insert(q[0]);int goal=sz(T0)-1;int steps=0;while(!q.empty()&&steps++<20000){S s=q.back();q.pop_back();int i=id(s[0]);if(i<0||!F[i])continue;T8 A=add(s[1],s[2]);
   for(auto&e:Cn[i].s[j]){T8 r=add(s[0],e.first,-1);if(!ge0(add(r,B,-1)))continue;int m=id(add(r,A));if(m<0||!F[m]||!good(i,j,e.first,m,A,false))continue;for(auto&u:Cn[m].s[j]){const T8&L2=u.first;if(!ge0(add(add(Cn[m].t,B,-1),L2,-1)))continue;int m2=id(add(add(Cn[m].t,L2,-1),e.first));if(m2<0||!F[m2]||!good(m,j,L2,m2,e.first,true))continue;
      for(auto&P:sub){if(!fits(P,td,tl)||!ge0(add(L2,P,-1)))continue;T8 R=add(L2,P,-1);if(!fits(R,D[j]-td,Lt[j]-tl))continue;/* identity of x: compare types; x has left T when T holds fewer men of its colour-type than possible */if(sz(P)>=goal&&P[x]<T0[x])return true;S t={Cn[m2].t,P,R};if(seen.insert(t).second)q.push_back(t);}}}}
  return false;}
int main(int c,char**v){cap=atoi(v[1]);ifstream f("wt.txt");string k;long T,G;int q;while(f>>k>>T>>G>>q){Ct x;x.t=rd(k);x.T=T;x.G=G;for(int i=0;i<q;i++){int j;string l;array<long,3> a;f>>j>>l>>a[0]>>a[1]>>a[2];x.s[j][rd(l)]=a;}if(!G)continue;for(int s=0;s<4;s++){Ct y;y.t=sy(x.t,s);y.T=T;y.G=G;if(ix.count(y.t)||!capok(y.t))continue;for(int j=0;j<3;j++)for(auto&e:x.s[j])y.s[(s&2)&&j<2?1-j:j][sy(e.first,s)]=e.second;ix[y.t]=Cn.size();Cn.push_back(y);}}
 int n=Cn.size();function<void(T8&,int,int)> g=[&](T8&t,int k,int left){if(k==8){sub.push_back(t);return;}for(int e=0;e<=left;e++){t[k]=e;g(t,k+1,left-e);}t[k]=0;};T8 z{};g(z,0,3);
 for(int a=0;a<4;a++)for(int b=4;b<8;b++){if(a==3&&b==7)continue;T8 B{};B[a]++;B[b]++;
  auto clos=[&](vector<char> in,int chi,int x){// chi: -1 none, 0 dark-suited, 1 light-suited extra man; x: reserved third type or -1
    auto prop=[&](const T8&t){T8 o=add(t,B,-1);if(!ge0(o))return false;if(chi<0)return true;int s=sz(o)-(chi==0?o[2]+o[6]:o[1]+o[5]);if(x>=0&&o[x]>0){bool sx=!(chi==0?(x==2||x==6):(x==1||x==5));s-=sx;}return s>0;};
    for(int i=0;i<n;i++)in[i]=in[i]&&prop(Cn[i].t);bool ch=true;while(ch){ch=false;for(int i=0;i<n;i++)if(in[i]){Ct&C=Cn[i];bool ok=true;for(int j=0;j<2&&ok;j++)for(auto&A:sub){if(!fits(A,D[j],Lt[j])||!capok(add(C.t,A)))continue;bool have=false;for(auto&e:C.s[j]){T8 r=add(C.t,e.first,-1);if(!ge0(add(r,B,-1)))continue;int m=id(add(r,A));if(m<0||!in[m]||!good(i,j,e.first,m,A,false))continue;have=true;break;}if(!have){ok=false;break;}}if(!ok){in[i]=0;ch=true;}}}return in;};
  vector<char> all(n,1),F=clos(all,-1,-1);int tot=0,k0=0;for(int i=0;i<n;i++){if(ge0(add(Cn[i].t,B,-1)))tot++;k0+=F[i];}printf("%s%s Fam %d/%d;",NM[a],NM[b],k0,tot);
  // which contents are outside
  for(int x=-1;x<8;x++){long pf=0,pt=0;string ex;int lost=0,have=0;vector<char> FF[2];for(int chi=0;chi<2;chi++){FF[chi]=clos(F,chi,x);for(int i=0;i<n;i++)if(F[i]){T8 o=add(Cn[i].t,B,-1);int s=sz(o)-(chi==0?o[2]+o[6]:o[1]+o[5]);if(x>=0&&o[x]>0&&!(chi==0?(x==2||x==6):(x==1||x==5)))s--;if(s>0){have++;if(!FF[chi][i])lost++;}}}
   // PK. x reserved man (never parked): place 0 none/elsewhere, 1 in the window, 2 on T, 3 on Z.  goal: |T'-x|+1 free men on T (mode 0), or, when no suited man is at hand, x leaves T (mode 1)
   for(int j=0;j<2;j++)for(int td=0;td<=D[j];td++)for(int tl=0;tl<=Lt[j];tl++)if(td+tl)for(auto&Tp:sub){if(!fits(Tp,td,tl))continue;for(auto&AZ:sub){if(!fits(AZ,D[j]-td,Lt[j]-tl))continue;T8 A=add(Tp,AZ);
      for(int pl=(x<0?0:1);pl<=(x<0?0:3);pl++){if(pl==2&&!Tp[x])continue;if(pl==3&&!AZ[x])continue;T8 Tf=Tp;if(pl==2)Tf[x]--;if(pl!=2&&sz(Tf)==td+tl)continue;
      for(int i=0;i<n;i++)if(F[i]&&capok(add(Cn[i].t,A))){Ct&C=Cn[i];T8 Of=add(C.t,B,-1);if(pl==1){if(!Of[x])continue;Of[x]--;}
          bool any=false;for(int e=0;e<8;e++)if(Of[e]){T8 q=Tf;q[e]++;if(fits(q,td,tl))any=true;}if(!any&&pl!=2)continue;if(pl==2){int cb=x/4*4;if(Of[cb]||Of[cb+3])continue;/* another flexible man of this colour is in the window and takes the role of x */}int goal=sz(Tf)+(pl==2?0:1);
          pt++;bool ok=false;for(auto&e:C.s[j]){T8 r=add(C.t,e.first,-1);if(!ge0(add(r,B,-1)))continue;bool xw=x>=0&&(pl!=1||e.first[x]==0);/* x still in the window after the move */int m=id(add(r,A));if(m<0||!F[m]||!good(i,j,e.first,m,A,false))continue;Ct&N=Cn[m];
             for(auto&u:N.s[j]){const T8&L2=u.first;T8 rest=add(add(N.t,B,-1),L2,-1);if(!ge0(rest))continue;int m2=id(add(add(N.t,L2,-1),e.first));if(m2<0||!F[m2]||!good(m,j,L2,m2,e.first,true))continue;
                 // can the men of L2 be put on the strip so that >= goal of them, x not among them, stand on T and the rest on Z
                 bool xl=xw&&rest[x]<1;/* x is itself left on the strip: it must go to Z */T8 q=L2;int zd=D[j]-td,zl=Lt[j]-tl;if(xl){q[x]--;if(x==2||x==6){if(--zl<0)continue;}else if(x==1||x==5){if(--zd<0)continue;}else{if(zd+zl==0)continue;if(zd>=zl)zd--;else zl--;}}
                 int d=q[1]+q[5],l=q[2]+q[6],fl=sz(q)-d-l;bool z2=false;for(int fd=0;fd<=min(d,td)&&!z2;fd++)for(int fk=0;fk<=min(l,tl)&&!z2;fk++)for(int ff=0;ff<=min(fl,td+tl-fd-fk)&&!z2;ff++)if(fd+fk+ff>=goal&&d-fd<=zd&&l-fk<=zl&&(d-fd)+(l-fk)+(fl-ff)<=zd+zl)z2=true;if(!z2)continue;ok=true;break;}
             if(ok)break;}
          if(!ok&&pl==2&&trips(C.t,Tp,AZ,j,td,tl,x,B,F))ok=true;if(!ok){pf++;if(ex.size()<60)ex+=" p"+to_string(pl)+":"+st(C.t)+"/"+to_string(td)+to_string(tl)+"/"+st(Tp)+"/"+st(AZ);}}}}}
   printf(" x=%s: FS lost %d of %d, PK fail %ld of %ld%s;",x<0?"-":NM[x],lost,have,pf,pt,ex.c_str());}
  puts("");fflush(stdout);}}
