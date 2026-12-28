// W1 for typed windows: from window w (content pair + at most N-2 others, at most 2+2 bishops among the others, good placement) to a linked window w' with any men on the new strip.
// all king pairs at distance >= 2.  greatest closed family per geometric type of the pair (mask, transform).  usage: tw1 M(table men) Nmax mode
#include <bits/stdc++.h>
using namespace std;typedef array<signed char,8> T8;typedef uint64_t u64;
struct Sh{int t,a,b;};static int M,NM,mode;
static unordered_map<int,int> CI,SI;static vector<T8> CL,SL;static int code(const T8&t){int r=0;for(int i=0;i<8;i++)r=r*7+t[i];return r;}
struct Tab{vector<char> ok;vector<Sh> s[2];const Sh*get(int c,int e,int l)const{const Sh&x=s[e][(size_t)c*165+l];return x.t?&x:0;}};static map<array<int,2>,Tab> TB;
static T8 rd(const string&k){T8 t;for(int i=0;i<8;i++)t[i]=k[i]-'0';return t;}
static Tab&tab(int w,int b){auto it=TB.find({w,b});if(it!=TB.end())return it->second;Tab&t=TB[{w,b}];t.ok.assign(CL.size(),0);for(auto&v:t.s)v.assign(CL.size()*165,{0,0,0});for(int part=5;part<=M;part++){ifstream f("t/"+string(part==5?"T5":"S6")+"_"+to_string(w)+"_"+to_string(b)+"_"+to_string(mode));if(!f.good()){puts("missing table");exit(1);}string k;long T,G;size_t a,c;while(f>>k>>T>>G>>a>>c){int id=CI.at(code(rd(k)));t.ok[id]=G>0;for(int e=0;e<2;e++)for(size_t i=0;i<(e?c:a);i++){string l;long x,y,z;f>>l>>x>>y>>z;t.s[e][(size_t)id*165+SI.at(code(rd(l)))]={(int)x,(int)y,(int)z};}}}return t;}
static int sz(const T8&t){int s=0;for(int x:t)s+=x;return s;}static T8 add(T8 a,const T8&b,int f){for(int i=0;i<8;i++)a[i]+=f*b[i];return a;}static bool ge0(const T8&a){for(int x:a)if(x<0)return false;return true;}
static vector<pair<int,int>> masks;static bool kn(int a,int b){int x=abs(a%8-b%8),y=abs(a/8-b/8);return x*y==2;}static int ds(int a,int b){return max(abs(a%8-b%8),abs(a/8-b/8));}
struct W{int c[12];int w,b;int f,sw,dl;/*transform to the canonical window*/int cw,cb;};
static int refl(int i,int f){int l=i%4,s=i/4;if(f&1)l=3-l;if(f&2)s=2-s;return l+4*s;}
static void canon(W&x){for(int f=0;f<4;f++){int a=0,c=0;for(int i=0;i<12;i++){if(x.w>>i&1)a|=1<<refl(i,f);if(x.b>>i&1)c|=1<<refl(i,f);}for(int sw=0;sw<2;sw++){for(auto&m:masks)if(m.first==(sw?c:a)&&m.second==(sw?a:c)){if(sw&&mode)continue;x.f=f;x.sw=sw;x.cw=m.first;x.cb=m.second;int q=x.c[refl(0,f)];x.dl=((q%8+q/8)&1);return;}}}printf("no canonical mask %d %d\n",x.w,x.b);exit(1);}
static T8 tr(const W&x,T8 t){if(x.sw)for(int i=0;i<4;i++)swap(t[i],t[i+4]);if(x.dl){swap(t[1],t[2]);swap(t[5],t[6]);}return t;}
static int PO=0;static long missing=0;int main(int ac,char**av){if(ac>4)PO=atoi(av[4]);M=atoi(av[1]);NM=atoi(av[2]);mode=atoi(av[3]);{T8 z{};function<void(int,int,int)> g=[&](int k,int l,int w){if(k==8){auto&V=w?SL:CL;(w?SI:CI)[code(z)]=V.size();V.push_back(z);return;}for(int e=0;e<=l;e++){z[k]=e;g(k+1,l-e,w);}z[k]=0;};g(0,M,0);g(0,3,1);}vector<T8> OL;for(auto&t:CL)if(sz(t)<=NM-2&&t[1]+t[5]<=2&&t[2]+t[6]<=2)OL.push_back(t);{ifstream f("masks.txt");int a,b,n;while(f>>a>>b>>n)masks.push_back({a,b});}
 vector<T8> sub;{T8 z{};function<void(int,int)> g=[&](int k,int l){if(k==8){sub.push_back(z);return;}for(int e=0;e<=l;e++){z[k]=e;g(k+1,l-e);}z[k]=0;};g(0,3);}
 // collect geometric types
 vector<array<int,12>> WS;for(int r=0;r<2;r++)for(int x=0;x<8-(r?2:3);x++)for(int y=0;y<8-(r?3:2);y++){array<int,12> c;for(int i=0;i<12;i++){int l=i%4,s=i/4;c[i]=r?(y+l)*8+x+s:(y+s)*8+x+l;}WS.push_back(c);}
 set<vector<int>> done;long types=0,cases=0,fail=0;map<string,long> FT;
 for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(ds(a,b)>=2){vector<W> V;for(auto&c:WS){W x;x.w=x.b=0;bool ok=true;for(int i=0;i<12;i++){x.c[i]=c[i];if(ds(c[i],a)<2||ds(c[i],b)<2)ok=false;if(kn(c[i],b))x.w|=1<<i;if(kn(c[i],a))x.b|=1<<i;}if(!ok)continue;V.push_back(x);}
  for(auto&p:V)for(auto&q:V){int cm=0;for(int i:p.c)for(int j:q.c)cm+=i==j;if(cm!=9)continue;W P=p,Q=q;
    // strips: end of p outside q, end of q outside p
    auto end=[&](const W&x,const W&y){int e=-1;for(int i=0;i<12;i++){bool in=false;for(int j:y.c)in|=j==x.c[i];if(!in){int q=i%4;if(q==0)e=0;else if(q==3)e=1;else return -9;}}return e;};int ep=end(P,Q),eq=end(Q,P);if(ep<0||eq<0)continue;/* the 9 common squares must be the rest beside an end column */
    // geometric key: positions of q's cells relative to p with masks
    vector<int> key={P.w,P.b,(P.c[0]%8+P.c[0]/8)&1};for(int i=0;i<12;i++){int j;for(j=0;j<12;j++)if(P.c[j]==Q.c[i])break;key.push_back(j);}key.push_back(Q.w);key.push_back(Q.b);key.push_back((Q.c[0]%8+Q.c[0]/8)&1);if(!done.insert(key).second)continue;types++;
    canon(P);canon(Q);if(M==6){bool h=true;for(auto&z:{P,Q})h&=ifstream("t/S6_"+to_string(z.cw)+"_"+to_string(z.cb)+"_"+to_string(mode)).good();if(!h){missing++;continue;}}Tab&tp=tab(P.cw,P.cb),&tq=tab(Q.cw,Q.cb);int cp=P.f&1?1-ep:ep,cq=Q.f&1?1-eq:eq;
    for(int x=0;x<4;x++)for(int y=4;y<8;y++){if(x==3&&y==7)continue;if((x==1||x==2)&&y==x+4)continue;if(PO&&x!=0&&y!=4)continue;T8 B{};B[x]++;B[y]++;
     // precompute translated indices
     vector<int> tpC(CL.size()),tqC(CL.size()),tpS(165),tqS(165);for(size_t i=0;i<CL.size();i++)tpC[i]=CI[code(tr(P,CL[i]))],tqC[i]=CI[code(tr(Q,CL[i]))];for(int i=0;i<165;i++)tpS[i]=SI[code(tr(P,SL[i]))],tqS[i]=SI[code(tr(Q,SL[i]))];
     vector<int> As;for(int i=0;i<165;i++){T8 z{};z[0]=1;z[4]=1;T8 zz=add(z,SL[i],1);if(sz(zz)>M)continue;if(tq.get(tqC[CI[code(zz)]],cq,tqS[i]))As.push_back(i);}
     for(auto&oo:OL){if(2+sz(oo)>NM||oo[1]+oo[5]>2||oo[2]+oo[6]>2)continue;T8 c=add(oo,B,1);int ic=tpC[CI[code(c)]];if(!tp.ok[ic])continue;
      struct LL{T8 r;int slack;};vector<LL> Ls;for(int l=0;l<165;l++){T8 r=add(oo,SL[l],-1);if(!ge0(r))continue;auto s1=tp.get(ic,cp,tpS[l]);if(!s1)continue;Ls.push_back({add(r,B,1),s1->t-s1->b});}
      for(int A:As){cases++;bool ok=false;for(auto&l:Ls){T8 c2=add(l.r,SL[A],1);T8 o=add(c2,B,-1);if(sz(c2)>NM||o[1]+o[5]>2||o[2]+o[6]>2)continue;int iq=tqC[CI[code(c2)]];if(!tq.ok[iq])continue;auto s2=tq.get(iq,cq,tqS[A]);if(!s2)continue;if(s2->a>l.slack){ok=true;break;}}
        if(!ok){fail++;static const char*N[8]={"wO","wD","wL","wN","bO","bD","bL","bN"};string s=string(N[x])+N[y]+" others ";for(int i=0;i<8;i++)for(int e=0;e<oo[i];e++)s+=N[i];s+=" strip ";for(int i=0;i<8;i++)for(int e=0;e<SL[A][i];e++)s+=N[i];FT[s]++;}}}}}}
 printf("types without table %ld; ",missing);printf("tables %d, at most %d men in the window, mode %d: geometric types %ld, cases %ld, failures %ld (kinds %zu)\n",M,NM,mode,types,cases,fail,FT.size());int n=0;for(auto&f:FT)if(n++<25)printf("  %s : %ld\n",f.first.c_str(),f.second);}
