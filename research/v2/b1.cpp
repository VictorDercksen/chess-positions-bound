// stage B feasibility: state after stage A. every king line is closed at distance 1 or 2 (or is empty and has length <=2). For all patterns: region of free windows and peeling.
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;static int pc(u64 x){return __builtin_popcountll(x);}
static const int dx8[8]={1,0,-1,0,1,-1,-1,1},dy8[8]={0,1,0,-1,1,1,-1,-1};static const int KNw[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
static u64 KNA[64],KA[64],WM[200];static int nWM;static vector<int> LK[200];
static void ini(){for(int s=0;s<64;s++){KNA[s]=KA[s]=0;for(auto&k:KNw){int x=s%8+k[0],y=s/8+k[1];if(x>=0&&y>=0&&x<8&&y<8)KNA[s]|=1ull<<(y*8+x);}for(int d=0;d<8;d++){int x=s%8+dx8[d],y=s/8+dy8[d];if(x>=0&&y>=0&&x<8&&y<8)KA[s]|=1ull<<(y*8+x);}}
 for(int rot=0;rot<2;rot++){int W=rot?3:4,H=rot?4:3;for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){u64 m=0;for(int i=0;i<W;i++)for(int j=0;j<H;j++)m|=1ull<<((y+j)*8+x+i);WM[nWM++]=m;}}for(int i=0;i<nWM;i++)for(int j=0;j<nWM;j++)if(i!=j&&pc(WM[i]&WM[j])>=9)LK[i].push_back(j);}
static inline u64 slide(int k,int s,u64 pass){u64 d=0;if(k==3)return KNA[s];for(int e=(k==2?4:0);e<(k==1?4:8);e++){int x=s%8+dx8[e],y=s/8+dy8[e];while(x>=0&&y>=0&&x<8&&y<8){u64 b=1ull<<(y*8+x);if(!(b&pass))break;d|=b;x+=dx8[e];y+=dy8[e];}}return d;}
static u64 flood(int k,u64 from,u64 pass,u64 stop){u64 seen=from,fr=from;while(fr){int s=__builtin_ctzll(fr);fr&=fr-1;u64 d=slide(k,s,pass)&stop&~seen;seen|=d;fr|=d;}return seen;}
static vector<u64> comps(u64 M){vector<u64> r;static char v[200],f[200];for(int i=0;i<nWM;i++)f[i]=!(WM[i]&~M),v[i]=0;for(int i=0;i<nWM;i++)if(f[i]&&!v[i]){u64 R=0;vector<int> S={i};v[i]=1;while(!S.empty()){int w=S.back();S.pop_back();R|=WM[w];for(int j:LK[w])if(f[j]&&!v[j])v[j]=1,S.push_back(j);}r.push_back(R);}return r;}
static string nm(int s){return string(1,'a'+s%8)+char('1'+s/8);}
int main(int c,char**v){ini();int md=atoi(v[1]);double M0=0,M1=0;auto in=[&](int s){return s%8>0&&s%8<7&&s/8>0&&s/8<7;};map<int,array<double,3>> Q;
 for(int a=0;a<64;a++)for(int b=0;b<64;b++){int x=a%8,y=a/8;if(x>3||y>x)continue;int ds=max(abs(a%8-b%8),abs(a/8-b/8));if(ds<md)continue;if(in(a)&&!in(b))continue;// a = the more exposed king up to symmetry
   // rays
   struct Ry{int s,o;};vector<Ry> r;for(int k=0;k<2;k++){int z=k?b:a;for(int d=0;d<8;d++){int X=z%8+dx8[d],Y=z/8+dy8[d];if(X<0||Y<0||X>7||Y>7)continue;int s=Y*8+X;X+=dx8[d];Y+=dy8[d];int o=(X<0||Y<0||X>7||Y>7)?-1:Y*8+X;r.push_back({s,o});}}
   int n=r.size();u64 K=1ull<<a|1ull<<b,NS=KNA[a]|KNA[b];double tot=0,ok=0,pe=0;int worst=99;mt19937 g(a*64+b);int S=400;for(int it=0;it<S;it++){u64 C=0,E2=0;int cl=0;for(auto&t:r){double p=.45+(g()%1000)/1e5;bool one=(g()%1000)/1000.0<p;if(one){C|=1ull<<t.s;cl++;}else{E2|=1ull<<t.s;if(t.o>=0){if((g()%1000)<750||1){C|=1ull<<t.o;cl++;}}}}
     E2&=~C;u64 M=~(K|C|E2|NS);auto R=comps(M);u64 B=0;for(u64 q:R)if(pc(q)>pc(B))B=q;tot++;int men=26-pc(C);if(pc(B)<men+6)continue;worst=min(worst,pc(B));ok++;
     u64 E=B,todo=~(K|C|E2|B),oo=0,od=0;for(int i=0;i<n;i++)if(E2>>r[i].s&1){/* open neighbour: orth or diag of its king */}for(int k=0;k<2;k++){int z=k?b:a;for(u64 q=E2&KA[z];q;q&=q-1){int s=__builtin_ctzll(q);if(s%8==z%8||s/8==z/8)oo|=1ull<<s;else od|=1ull<<s;}}
     bool ch=true;while(ch){ch=false;for(u64 m=todo;m;m&=m-1){int z=__builtin_ctzll(m);bool g2=true;for(int k=0;k<4&&g2;k++){u64 stop=k==3?(E|E2)&~NS:(E|E2)&~(k<2?oo:0)&~(k==0||k==2?od:0);g2=flood(k,1ull<<z,E|E2,stop)&B;}if(g2){E|=1ull<<z;todo&=~(1ull<<z);ch=true;}}}pe+=!todo;}
   int t=in(a)+in(b);auto&q=Q[t*10+ds];q[0]+=1;q[1]+=ok/tot;q[2]+=pe/tot;M0++;M1+=pe/tot;if(c>2)printf("%s%s region ok %.2f all peeled %.2f\n",nm(a).c_str(),nm(b).c_str(),ok/tot,pe/tot);}
 for(auto&q:Q)printf("interior %d dist %d: pairs %.0f region %.3f peeled %.3f\n",q.first/10,q.first%10,q.second[0],q.second[1]/q.second[0],q.second[2]/q.second[0]);}
