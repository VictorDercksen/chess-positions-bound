// own implementation of the region lemma L3 (statement of REPORT section 2), window table = the earlier referee's mywin.txt
#pragma once
#include "my.hpp"
#include <unordered_map>
#include <array>
#define PC(x) __builtin_popcountll(x)
namespace L3{ typedef unsigned __int128 U;
static int TI[5][5][7];static vector<array<int,3>> TR;static U FAM[4096];static U FREE33;
struct Caps{int D,L,N;};
static int refl(int m,bool v,bool h){int o=0;for(int i=0;i<12;i++)if(m>>i&1){int r=i/4,c=i%4;if(v)r=2-r;if(h)c=3-c;o|=1<<(4*r+c);}return o;}
struct Wn{u64 m;int sq[12];};static vector<Wn> WN;static vector<vector<int>> ADJ;
static void init(){memset(TI,-1,sizeof TI);for(int d=0;d<5;d++)for(int l=0;l<5;l++)for(int o=0;d+l+o<=6;o++){TI[d][l][o]=TR.size();TR.push_back({d,l,o});}
 static unsigned char seen[4096][5][5][7],bad[4096][5][5][7];static bool conn[5][5][7];memset(conn,1,sizeof conn);FILE*f=fopen("/home/claude/r3/tracks/check_lower/mywin.txt","r");char ln[200];while(fgets(ln,200,f)){int m,q,r,n,d,l,P2=0;long long T=0,G=0;char a[8]="",b[8]="";int c=sscanf(ln,"%d %d %d %d %d %d %lld %lld %7s %d %7s",&m,&q,&r,&n,&d,&l,&T,&G,a,&P2,b);if(d>4||l>4)continue;int o=q+r+n;seen[m][d][l][o]=1;if(c<11||T==0||a[0]!='1'||a[1]!='1'||P2!=15)bad[m][d][l][o]=1;if(m==0&&!(c==11&&b[1]=='1'))conn[d][l][o]=0;}fclose(f);
 for(int m=0;m<4096;m++)FAM[m]=1;for(int m=0;m<4096;m++)for(auto&t:TR){int d=t[0],l=t[1],o=t[2];if(!seen[m][d][l][o]||bad[m][d][l][o])continue;FAM[m]|=(U)1<<TI[d][l][o];FAM[refl(m,1,0)]|=(U)1<<TI[d][l][o];FAM[refl(m,0,1)]|=(U)1<<TI[l][d][o];FAM[refl(m,1,1)]|=(U)1<<TI[l][d][o];}
 FREE33=0;for(auto&t:TR)if(t[0]<=3&&t[1]<=3&&t[0]+t[1]+t[2]<=5){FREE33|=(U)1<<TI[t[0]][t[1]][t[2]];if(t[0]+t[1]+t[2]&&!conn[t[0]][t[1]][t[2]]){puts("free window not connected");exit(1);}}
 for(int o=0;o<2;o++){int h=o?4:3,w=o?3:4;for(int y=0;y+h<=8;y++)for(int x=0;x+w<=8;x++){Wn z;z.m=0;for(int i=0;i<12;i++){int r=i/4,c=i%4;if((x+y)&1)c=3-c;int Y=y+(o?c:r),X=x+(o?r:c);z.sq[i]=Y*8+X;z.m|=1ull<<z.sq[i];if(dark(z.sq[i])!=((i/4+i%4)%2==0)){puts("parity");exit(1);}}WN.push_back(z);}}
 // canonical column reflected when the corner is light: masks are taken in canonical coordinates, so colours are right
 ADJ.resize(WN.size());for(size_t i=0;i<WN.size();i++)for(size_t j=0;j<WN.size();j++)if(i!=j&&PC(WN[i].m&WN[j].m)>=8)ADJ[i].push_back(j);}
struct Sys{u64 R=0;Caps c;vector<int> ws;bool in[64];U F[64];};
// content T of i goes to j: for every new content Y and every chosen class a split exists. park: 0/1 bishop colour, 2 other: that man stays behind on s (not counted in TD/TL), chosen class not needed
static bool split0(int d,int l,int o,U G,int TD,int TL,int OD,int OL,int YD,int YL,Caps c,int park){int pd=park==0,pl=park==1,po=park==2;d-=pd;l-=pl;o-=po;if(d<0||l<0||o<0)return true;int tot=d+l+o+(park>=0);
 for(int yd=0;yd<=YD&&d+pd+yd<=c.D;yd++)for(int yl=0;yl<=YL&&l+pl+yl<=c.L;yl++)for(int yo=0;yd+yl+yo<=YD+YL&&tot+yd+yl+yo<=c.N;yo++){
  for(int ch=0;ch<4;ch++){if(park>=0){if(ch<3)continue;}else{if(ch==0&&!d)continue;if(ch==1&&!l)continue;if(ch==2&&!o)continue;if(ch==3&&d+l+o)continue;}
   bool ok=false;for(int rd=max(0,d-TD);rd<=min(d,OD)&&!ok;rd++)for(int rl=max(0,l-TL);rl<=min(l,OL)&&!ok;rl++)for(int ro=0;ro<=o&&!ok;ro++){if(rd+rl+ro>OD+OL)break;if((d-rd)+(l-rl)+(o-ro)>TD+TL)continue;if((ch==0&&!rd)||(ch==1&&!rl)||(ch==2&&!ro))continue;int a=rd+yd,b=rl+yl,e=ro+yo;if(a>4||b>4||a+b+e>6)continue;if(G>>TI[a][b][e]&1)ok=true;}
   if(!ok)return false;}}
 return true;}
struct K{u64 a,b,c;bool operator==(const K&o)const{return a==o.a&&b==o.b&&c==o.c;}};struct KH{size_t operator()(const K&k)const{u64 h=k.a*0x9e3779b97f4a7c15ull;h=(h^(h>>31)^k.b)*0xbf58476d1ce4e5b9ull;h=(h^(h>>29)^k.c)*0x94d049bb133111ebull;return h^(h>>32);}};static unordered_map<K,bool,KH> memo;
static bool split(const array<int,3>&t,U G,u64 T,u64 O,u64 Y,Caps c,int park){int v[6]={PC(T&DARK),PC(T&~DARK),PC(O&DARK),PC(O&~DARK),PC(Y&DARK),PC(Y&~DARK)};u64 k=t[0]|t[1]<<3|t[2]<<6;for(int x:v)k=k<<4|x;k=k<<3|c.D;k=k<<3|c.L;k=k<<5|min(c.N,31);k=k<<3|(park+1);K q{(u64)G,(u64)(G>>64),k};auto it=memo.find(q);if(it!=memo.end())return it->second;if(memo.size()>4000000)memo.clear();return memo[q]=split0(t[0],t[1],t[2],G,v[0],v[1],v[2],v[3],v[4],v[5],c,park);}
static int TIE=0;static mt19937 tbr(5);
static bool fix(u64 R,Caps c,vector<int> cand,Sys&S){if(TIE)shuffle(cand.begin(),cand.end(),tbr);S.R=R;S.c=c;
 while(true){memset(S.in,0,sizeof S.in);if(cand.empty())return false;for(int i:cand){S.in[i]=1;int m=0;for(int k=0;k<12;k++)if(!(R>>WN[i].sq[k]&1))m|=1<<k;int D=PC(WN[i].m&R&DARK),L=PC(WN[i].m&R&~DARK);U G=0;for(size_t t=0;t<TR.size();t++)if((FAM[m]>>t&1)&&TR[t][0]<=min(c.D,D)&&TR[t][1]<=min(c.L,L)&&TR[t][0]+TR[t][1]+TR[t][2]<=min(c.N,D+L))G|=(U)1<<t;S.F[i]=G;}
  auto obs=[&](int i){return PC(WN[i].m&~R);};auto lost=[&](int i){u64 A=WN[i].m&R;return (c.D&&(A&DARK)&&!(S.F[i]>>TI[1][0][0]&1))||(c.L&&(A&~DARK)&&!(S.F[i]>>TI[0][1][0]&1))||!(S.F[i]>>TI[0][0][1]&1)||!(S.F[i]&1);};
  int rm=-1;for(bool ch=true;ch&&rm<0;){ch=false;for(int i:cand)for(size_t t=0;t<TR.size();t++)if(S.F[i]>>t&1)for(int j:ADJ[i])if(S.in[j]){u64 a=WN[i].m&R,b=WN[j].m&R;if(!split(TR[t],S.F[j],a&~b,a&b,b&~a,c,-1)){S.F[i]&=~((U)1<<t);ch=true;break;}}
   for(int i:cand)if(lost(i)){int w=i;for(int j:ADJ[i])if(S.in[j]&&obs(j)>obs(w))w=j;if(rm<0||obs(w)>obs(rm))rm=w;}}
  if(rm<0)break;cand.erase(find(cand.begin(),cand.end(),rm));}
 S.ws=cand;return true;}
// restrict S to the linked component with the largest cover (or containing window w0)
static u64 component(Sys&S,int w0=-1){u64 best=0;vector<int> bw;vector<char> v(64,0);for(int s0:S.ws)if(!v[s0]&&(w0<0||s0==w0)){vector<int> q={s0};v[s0]=1;u64 m=0;for(size_t k=0;k<q.size();k++){m|=WN[q[k]].m&S.R;for(int j:ADJ[q[k]])if(S.in[j]&&!v[j]){v[j]=1;q.push_back(j);}}if(PC(m)>PC(best)){best=m;bw=q;}}S.ws=bw;memset(S.in,0,sizeof S.in);for(int i:bw)S.in[i]=1;return best;}
static bool build(u64 R,Caps c,Sys&S,u64*cov=0){int bc=-1;for(int q=0;q<=4;q++){vector<int> cand;u64 cv=0;for(size_t i=0;i<WN.size();i++)if(PC(WN[i].m&~R)<=q)cand.push_back(i),cv|=WN[i].m&R;if(cv!=R&&!cov)continue;Sys T;if(!fix(R,c,cand,T))continue;u64 b=component(T);if(PC(b)>bc){bc=PC(b);S=T;if(cov)*cov=b;}if(b==R)return true;
  if(TIE&&cv==R)for(int z=0;z<TIE;z++){Sys T2;if(!fix(R,c,cand,T2))continue;if(component(T2)==R){S=T2;if(cov)*cov=R;return true;}}}return false;}
static bool parked(const vector<int>&ord,int n){for(int N=0;N<=n;N++)for(int d=0;d<=4;d++)for(int l=0;l<=4&&d+l<=N;l++){int o=N-d-l,a=d,b=l;for(int s:ord){int&x=dark(s)?a:b;if(x)x--;else if(o)o--;}if(a+b+o)return false;}return true;}
static Caps capsAfter(const vector<int>&ord,int n){Caps c{0,0,0};for(int N=0;N<=n;N++)for(int d=0;d<=4;d++)for(int l=0;l<=4&&d+l<=N;l++){int o=N-d-l,a=d,b=l;for(int s:ord){int&x=dark(s)?a:b;if(x)x--;else if(o)o--;}c.D=max(c.D,a);c.L=max(c.L,b);c.N=max(c.N,a+b+o);}return c;}
static bool parkStep(const Sys&S,const Sys&S2,int s){bool dk=dark(s);int col=dk?0:1;
 for(int k=0;k<3;k++){Caps c=S.c;int&cc=dk?c.D:c.L;if(k==0&&!cc)continue;if(k)cc=0;if(k==2)c.N=min(c.N,c.D+c.L);int x=k==0?col:2;bool found=false;
  for(int i:S.ws){if(k<2&&!(WN[i].m>>s&1))continue;bool all=true;for(size_t t=0;t<TR.size()&&all;t++)if(S.F[i]>>t&1){auto T=TR[t];if(T[0]>c.D||T[1]>c.L||T[0]+T[1]+T[2]>c.N)continue;if(k==2){if(T[2])continue;if(!(S2.in[i]&&(S2.F[i]>>t&1)))all=false;continue;}
     if(!T[x])continue;auto V=T;V[x]--;if(S2.in[i]&&(S2.F[i]>>TI[V[0]][V[1]][V[2]]&1))continue;bool g=false;for(int j:ADJ[i])if(S.in[j]&&S2.in[j]&&!(WN[j].m>>s&1)){u64 a=WN[i].m&S.R,b=WN[j].m&S.R;if(split(T,S2.F[j],a&~b&~(1ull<<s),a&b,b&~a,c,x)){g=true;break;}}if(!g)all=false;}
   if(all){found=true;break;}}
  if(!found)return false;}
 return true;}
static long budget;
static bool park(const Sys&S,vector<int>&ord,int n,int mode,mt19937&rg){if(parked(ord,n))return true;if(--budget<0)return false;vector<pair<int,int>> kv;for(int s=0;s<64;s++)if(S.R>>s&1){int x=s&7,y=s>>3,cov=0;for(int i:S.ws)cov+=WN[i].m>>s&1;int k;switch(mode){case 0:k=cov;break;case 1:k=y*8+x;break;case 2:k=(7-y)*8+x;break;case 3:k=x*8+y;break;case 4:k=(7-x)*8+y;break;case 5:k=(x+y)*8+cov;break;case 6:k=(14-x-y)*8+cov;break;case 7:k=(7+x-y)*8+cov;break;case 8:k=(7-x+y)*8+cov;break;default:k=cov*4+rg()%24;}kv.push_back({k,s});}sort(kv.begin(),kv.end());int tries=0;
 for(auto&z:kv){int s=z.second;ord.push_back(s);if(parked(ord,n)){ // last man: only the step itself
    Caps c=capsAfter(ord,n);if(c.N==0){Sys E;E.R=S.R&~(1ull<<s);memset(E.in,0,sizeof E.in);for(int i:S.ws){E.in[i]=1;E.F[i]=1;}E.c=c;E.ws=S.ws;if(parkStep(S,E,s))return true;}}
  Caps c=capsAfter(ord,n);if(c.N){Sys S2;if(build(S.R&~(1ull<<s),c,S2)&&parkStep(S,S2,s)){if(park(S2,ord,n,mode,rg))return true;if(++tries>=2){ord.pop_back();return false;}}}
  ord.pop_back();if(budget<0)return false;}
 return false;}
static bool useOrder(Sys S,const vector<int>&o,int n){vector<int> ord;for(int s:o){if(parked(ord,n))return true;ord.push_back(s);Caps c=capsAfter(ord,n);Sys S2;if(c.N==0){S2.R=S.R&~(1ull<<s);memset(S2.in,0,sizeof S2.in);for(int i:S.ws){S2.in[i]=1;S2.F[i]=1;}S2.c=c;S2.ws=S.ws;}else if(!build(S.R&~(1ull<<s),c,S2))return false;if(!parkStep(S,S2,s))return false;S=S2;}return parked(ord,n);}
static bool startWin(const Sys&S,u64 w){for(int i:S.ws)if(WN[i].m==w){if(w&~S.R)return false;for(size_t t=0;t<TR.size();t++)if((FREE33>>t&1)&&TR[t][0]<=S.c.D&&TR[t][1]<=S.c.L&&TR[t][0]+TR[t][1]+TR[t][2]<=S.c.N&&!(S.F[i]>>t&1))return false;return true;}return false;}
// full check. hint order optional. returns how
static bool check(u64 R,int n,const vector<int>*hint,Sys&S,vector<int>&ord,string&how,int extra=30,u64 seed=1){Caps c{4,4,n};if(!build(R,c,S)){TIE=12;bool g=build(R,c,S);if(!g){TIE=0;how="no cover";return false;}}struct Z{~Z(){TIE=0;}}z;if(hint&&useOrder(S,*hint,n)){how="given order";ord=*hint;return true;}mt19937 rg(seed);for(int m=0;m<9+extra;m++){ord.clear();budget=60;if(park(S,ord,n,m,rg)){how="own order, mode "+to_string(m);return true;}}how="no order";return false;}
}
