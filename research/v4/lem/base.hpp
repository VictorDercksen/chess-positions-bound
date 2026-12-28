// typed windows: tables, geometry of linked windows for all king pairs, contents.  A window is admissible if it has no king, no neighbour of a king, and at most one masked cell per colour
#pragma once
#include <bits/stdc++.h>
using namespace std;typedef array<signed char,8> T8;typedef uint64_t u64;
struct Sh{int t,a,b;};
static unordered_map<int,int> CI,SI;static vector<T8> CL,SL;static int code(const T8&t){int r=0;for(int i=0;i<8;i++)r=r*7+t[i];return r;}
static int sz(const T8&t){int s=0;for(int x:t)s+=x;return s;}static T8 add(T8 a,const T8&b,int f){for(int i=0;i<8;i++)a[i]+=f*b[i];return a;}static bool ge0(const T8&a){for(int x:a)if(x<0)return false;return true;}
static T8 rd(const string&k){T8 t;for(int i=0;i<8;i++)t[i]=k[i]-'0';return t;}
static const char*NM[8]={"wO","wD","wL","wN","bO","bD","bL","bN"};static string nm(const T8&t){string s;for(int q=0;q<8;q++)for(int e=0;e<t[q];e++)s+=NM[q];return s.empty()?"-":s;}
struct Tab{vector<char> ok;vector<Sh> s[2];const Sh*get(int c,int e,int l)const{const Sh&x=s[e][(size_t)c*165+l];return x.t?&x:0;}};static map<array<int,2>,Tab> TB;
static Tab&tab(int w,int b){auto it=TB.find({w,b});if(it!=TB.end())return it->second;Tab&t=TB[{w,b}];t.ok.assign(CL.size(),0);for(auto&v:t.s)v.assign(CL.size()*165,{0,0,0});
 for(int part=5;part<=6;part++){ifstream f("t/"+string(part==5?"T5":"S6")+"_"+to_string(w)+"_"+to_string(b)+"_0");if(!f.good()){puts("missing table");exit(1);}string k;long T,G;size_t a,c;while(f>>k>>T>>G>>a>>c){int id=CI.at(code(rd(k)));t.ok[id]=G>0;for(int e=0;e<2;e++)for(size_t i=0;i<(e?c:a);i++){string l;long x,y,z;f>>l>>x>>y>>z;t.s[e][(size_t)id*165+SI.at(code(rd(l)))]={(int)x,(int)y,(int)z};}}}return t;}
static vector<pair<int,int>> masks;static bool kn(int a,int b){int x=abs(a%8-b%8),y=abs(a/8-b/8);return x*y==2;}static int ds(int a,int b){return max(abs(a%8-b%8),abs(a/8-b/8));}
struct W{int c[12];int w,b;int f,sw,dl,cw,cb;};
static int refl(int i,int f){int l=i%4,s=i/4;if(f&1)l=3-l;if(f&2)s=2-s;return l+4*s;}
static void canon(W&x){for(int f=0;f<4;f++){int a=0,c=0;for(int i=0;i<12;i++){if(x.w>>i&1)a|=1<<refl(i,f);if(x.b>>i&1)c|=1<<refl(i,f);}for(int sw=0;sw<2;sw++)for(auto&m:masks)if(m.first==(sw?c:a)&&m.second==(sw?a:c)){x.f=f;x.sw=sw;x.cw=m.first;x.cb=m.second;int q=x.c[refl(0,f)];x.dl=((q%8+q/8)&1);return;}}printf("no canonical mask %d %d\n",x.w,x.b);exit(1);}
static T8 tr(const W&x,T8 t){if(x.sw)for(int i=0;i<4;i++)swap(t[i],t[i+4]);if(x.dl){swap(t[1],t[2]);swap(t[5],t[6]);}return t;}
struct TY{int p,q,cp,cq,ep,eq,key;W P,Q;};static vector<TY> Ts;static vector<W> ND;static map<array<int,3>,int> NI;
static bool validp(int x,int y){return !(x==3&&y==7)&&!((x==1||x==2)&&y==x+4);}
static bool valid(const T8&t){for(int x=0;x<4;x++)for(int y=4;y<8;y++)if(t[x]&&t[y]&&validp(x,y))return true;return false;}
static vector<int> VL;static vector<vector<int>> AD2;static int AD0(int r,int A){return AD2[r][A];}/* union of contents, at most 6 men, any validity */static vector<char> isV;static vector<vector<int>> SUB,RES,AD;
static int nodeid(const W&x){array<int,3> k={x.w,x.b,(x.c[0]%8+x.c[0]/8)&1};auto it=NI.find(k);if(it==NI.end()){it=NI.emplace(k,(int)NI.size()).first;ND.push_back(x);}return it->second;}
// restrict=true: masks as they occur during a king step are the same family (at most one cell per colour), so the king pairs alone give all of them; checked separately (stepmask.py)
static void setup(){ {ifstream f("masks.txt");int a,b,n;while(f>>a>>b>>n)masks.push_back({a,b});}
 {T8 z{};function<void(int,int,int)> g=[&](int k,int l,int w){if(k==8){auto&V=w?SL:CL;(w?SI:CI)[code(z)]=V.size();V.push_back(z);return;}for(int e=0;e<=l;e++){z[k]=e;g(k+1,l-e,w);}z[k]=0;};g(0,6,0);g(0,3,1);}
 vector<array<int,12>> WS;for(int r=0;r<2;r++)for(int x=0;x<8-(r?2:3);x++)for(int y=0;y<8-(r?3:2);y++){array<int,12> c;for(int i=0;i<12;i++){int l=i%4,s=i/4;c[i]=r?(y+l)*8+x+s:(y+s)*8+x+l;}WS.push_back(c);}
 int nw=WS.size();u64 wm[80];int par[80];for(int i=0;i<nw;i++){wm[i]=0;for(int s:WS[i])wm[i]|=1ull<<s;par[i]=(WS[i][0]%8+WS[i][0]/8)&1;}
 // relation of two linked windows: position of the cells of q in p
 struct R2{int p,q,rel,ep,eq;};vector<R2> rel;map<vector<int>,int> rid;for(int i=0;i<nw;i++)for(int j=0;j<nw;j++)if(i!=j&&__builtin_popcountll(wm[i]&wm[j])==9){vector<int> k;for(int c:WS[j]){int z;for(z=0;z<12;z++)if(WS[i][z]==c)break;k.push_back(z);}auto end=[&](int x,int y){int e=-1;for(int z=0;z<12;z++)if(!(wm[y]>>WS[x][z]&1)){int l=z%4;if(l==0)e=0;else if(l==3)e=1;else return -9;}return e;};int ep=end(i,j),eq=end(j,i);if(ep<0||eq<0){puts("strip is no end column");exit(1);}rel.push_back({i,j,rid.emplace(k,(int)rid.size()).first->second,ep,eq});}
 u64 KA_[64],KN_[64];for(int s=0;s<64;s++){KA_[s]=KN_[s]=0;for(int z=0;z<64;z++){if(ds(s,z)==1)KA_[s]|=1ull<<z;if(kn(s,z))KN_[s]|=1ull<<z;}}
 set<array<int,6>> done;auto scan=[&](u64 forb,u64 mw,u64 mb){int W_[80],B_[80];bool ok[80];for(int i=0;i<nw;i++){ok[i]=!(wm[i]&forb)&&__builtin_popcountll(wm[i]&mw)<=1&&__builtin_popcountll(wm[i]&mb)<=1;if(!ok[i])continue;W_[i]=B_[i]=0;for(int z=0;z<12;z++){if(mw>>WS[i][z]&1)W_[i]|=1<<z;if(mb>>WS[i][z]&1)B_[i]|=1<<z;}
   /* not admissible: masked cells of both colours, inner cells (l = 1, 2) of the two different long sides */ if(((W_[i]&0x6)&&(B_[i]&0x600))||((W_[i]&0x600)&&(B_[i]&0x6))){ok[i]=false;continue;}W x;copy(WS[i].begin(),WS[i].end(),x.c);x.w=W_[i];x.b=B_[i];nodeid(x);}
  for(auto&r:rel)if(ok[r.p]&&ok[r.q]){array<int,6> key={W_[r.p],B_[r.p],par[r.p],r.rel,W_[r.q],B_[r.q]};if(!done.insert(key).second)continue;TY t;copy(WS[r.p].begin(),WS[r.p].end(),t.P.c);t.P.w=W_[r.p];t.P.b=B_[r.p];copy(WS[r.q].begin(),WS[r.q].end(),t.Q.c);t.Q.w=W_[r.q];t.Q.b=B_[r.q];canon(t.P);canon(t.Q);t.p=nodeid(t.P);t.q=nodeid(t.Q);t.ep=r.ep;t.eq=r.eq;t.cp=t.P.f&1?1-r.ep:r.ep;t.cq=t.Q.f&1?1-r.eq:r.eq;Ts.push_back(t);}};
 // all king pairs at distance >= 2, at rest and while one king prepares a step to t (hostile knights then stay off the knight squares of t too)
 for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(ds(a,b)>=2){u64 f=KA_[a]|KA_[b]|1ull<<a|1ull<<b;scan(f,KN_[b],KN_[a]);for(int t=0;t<64;t++){if(ds(a,t)==1&&ds(t,b)>=2)scan(f,KN_[b],KN_[a]|KN_[t]);if(ds(b,t)==1&&ds(t,a)>=2)scan(f,KN_[b]|KN_[t],KN_[a]);}}
 for(auto&x:ND)canon(x);
 isV.assign(CL.size(),0);for(size_t i=0;i<CL.size();i++){auto&c=CL[i];if(valid(c)&&c[1]+c[5]<=3&&c[2]+c[6]<=3)VL.push_back(i),isV[i]=1;}
 SUB.resize(CL.size());RES.resize(CL.size());AD.resize(CL.size());for(size_t i=0;i<CL.size();i++){for(int l=0;l<165;l++){T8 r=add(CL[i],SL[l],-1);if(ge0(r))SUB[i].push_back(l),RES[i].push_back(CI[code(r)]);}AD[i].assign(165,-1);for(int l=0;l<165;l++){T8 r=add(CL[i],SL[l],1);if(sz(r)<=6&&isV[CI[code(r)]])AD[i][l]=CI[code(r)];}}
 AD2.resize(CL.size());for(size_t i=0;i<CL.size();i++){AD2[i].assign(165,-1);for(int l=0;l<165;l++){T8 r=add(CL[i],SL[l],1);if(sz(r)<=6)AD2[i][l]=CI[code(r)];}}
 printf("nodes %zu, linked pairs %zu, contents %zu\n",ND.size(),Ts.size(),VL.size());}
// translated indices of a window
struct TI{vector<int> c;int s[165];};static map<array<int,2>,TI> TIM;static TI&ti(const W&w){auto&t=TIM[{w.sw,w.dl}];if(t.c.empty()){t.c.resize(CL.size());for(size_t i=0;i<CL.size();i++)t.c[i]=CI[code(tr(w,CL[i]))];for(int i=0;i<165;i++)t.s[i]=SI[code(tr(w,SL[i]))];}return t;}
static vector<int> strips(const TY&t){Tab&tq=tab(t.Q.cw,t.Q.cb);TI&q=ti(t.Q);vector<int> A;for(int i=0;i<165;i++){T8 z{};z[0]=1;z[4]=1;if(tq.get(q.c[CI[code(add(z,SL[i],1))]],t.cq,q.s[i]))A.push_back(i);}return A;}
// global bounds: no side has 4 bishops of one square colour, at most 4 of one colour in all
static int NKN=getenv("NKN")?atoi(getenv("NKN")):99;// most knights of one side on R
static bool bounds(const T8&u,const T8&v){return u[3]+v[3]<=NKN&&u[7]+v[7]<=NKN&&u[1]+u[5]+v[1]+v[5]<=4&&u[2]+u[6]+v[2]+v[6]<=4&&u[1]+v[1]<=3&&u[5]+v[5]<=3&&u[2]+v[2]<=3&&u[6]+v[6]<=3;}
typedef vector<vector<char>> Fam;
// greatest closed subfamily of F0 : from every content, for every linked window and every content of the new strip there is a choice of men to leave that ends in the family again
static Fam closure(Fam F,int*rounds=0){vector<char> dirty(ND.size(),1);for(int it=0;it<200;it++){vector<char> nd(ND.size(),0);bool any=false;for(auto&t:Ts){if(it&&!dirty[t.q])continue;Tab&tp=tab(t.P.cw,t.P.cb),&tq=tab(t.Q.cw,t.Q.cb);TI&a=ti(t.P),&b=ti(t.Q);auto As=strips(t);auto&fp=F[t.p];auto&fq=F[t.q];for(int i:VL)if(fp[i]){if(!tp.ok[a.c[i]]){fp[i]=0;nd[t.p]=1;any=true;continue;}struct LL{int r,sl;};LL Ls[200];int nl=0;for(size_t j=0;j<SUB[i].size();j++){auto s=tp.get(a.c[i],t.cp,a.s[SUB[i][j]]);if(s)Ls[nl++]={RES[i][j],s->t-s->b};}
    for(int A:As){if(!bounds(CL[i],SL[A]))continue;bool ok=false;for(int j=0;j<nl&&!ok;j++){int c2=AD[Ls[j].r][A];if(c2<0||!fq[c2]||!tq.ok[b.c[c2]])continue;auto s=tq.get(b.c[c2],t.cq,b.s[A]);if(s&&s->a>Ls[j].sl)ok=true;}if(!ok){fp[i]=0;nd[t.p]=1;any=true;break;}}}}dirty=nd;if(!any){if(rounds)*rounds=it;break;}}return F;}
static void stat(const char*nme,const Fam&F0,const Fam&F){long st[7]={0},al[7]={0};size_t mn=1e9;for(size_t k=0;k<F.size();k++){size_t c=0;for(int i:VL)if(F0[k][i]){int z=sz(CL[i]);al[z]++;st[z]+=F[k][i];c+=F[k][i];}mn=min(mn,c);}printf("%s: smallest family %zu; share kept by number of men:",nme,mn);for(int z=2;z<7;z++)if(al[z])printf(" %d: %.4f",z,(double)st[z]/al[z]);puts("");fflush(stdout);}
