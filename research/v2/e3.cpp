// experiment 2: region = squares that are not king, guard, open, knight square; RL core + peeling, on random members of F
#include "rl.hpp"
static u64 X[4];static inline u64 rot(u64 a,int k){return a<<k|a>>(64-k);}static inline u64 rn(){u64 r=rot(X[1]*5,7)*9,t=X[1]<<17;X[2]^=X[0];X[3]^=X[1];X[1]^=X[2];X[0]^=X[3];X[2]^=t;X[3]=rot(X[3],45);return r;}
static const int dx8[8]={1,0,-1,0,1,-1,-1,1},dy8[8]={0,1,0,-1,1,1,-1,-1};static const int KNw[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
static u64 KNA[64],KA[64];static void ini(){for(int s=0;s<64;s++){KNA[s]=KA[s]=0;for(auto&k:KNw){int x=s%8+k[0],y=s/8+k[1];if(x>=0&&y>=0&&x<8&&y<8)KNA[s]|=1ull<<(y*8+x);}for(int d=0;d<8;d++){int x=s%8+dx8[d],y=s/8+dy8[d];if(x>=0&&y>=0&&x<8&&y<8)KA[s]|=1ull<<(y*8+x);}}}
static int zone(int s){int x=s%8,y=s/8;return (x==0||x==7)+(y==0||y==7);}
struct Pos{int b[64],k[2];u64 occ;};
static bool sample(Pos&P){for(int&x:P.b)x=-1;int ka=rn()&63,kb=rn()&63;if(ka==kb||KA[ka]>>kb&1)return false;u64 occ=0;int n=0;while(n<26){int s=rn()>>58;if(s==ka||s==kb||occ>>s&1)continue;occ|=1ull<<s;P.b[s]=rn()&7;n++;}P.occ=occ;P.k[0]=ka;P.k[1]=kb;
 for(int i=0;i<2;i++){for(int s=0;s<64;s++)if(KNA[P.k[i]]>>s&1&&P.b[s]==(i?3:7))return false;for(int d=0;d<8;d++){int x=P.k[i]%8+dx8[d],y=P.k[i]/8+dy8[d];while(x>=0&&y>=0&&x<8&&y<8){int m=P.b[y*8+x];if(m>=0){if((m>>2)!=i&&((m&3)==0||(m&3)==(d<4?1:2)))return false;break;}x+=dx8[d];y+=dy8[d];}}}
 int cn[2][5]={},nw=0;for(int s=0;s<64;s++)if(P.b[s]>=0){int m=P.b[s],q=m&3,co=m>>2;nw+=!co;int k=q==0?0:q==1?1:q==3?2:3+((s%8+s/8)&1);cn[co][k]++;}
 if(nw<11||nw>15)return false;for(int i=0;i<2;i++)if(!(cn[i][0]>=1&&cn[i][1]>=2&&cn[i][2]>=2&&cn[i][3]>=1&&cn[i][4]>=1))return false;return cn[0][3]+cn[1][3]<=4&&cn[0][4]+cn[1][4]<=4;}
int main(int c,char**v){int N=atoi(v[1]);mt19937_64 s0(atoi(v[2]));for(auto&x:X)x=s0();ini();load("gc6b.txt");int mode=atoi(v[3]);
 double n[3]={},st[3]={},cs[3]={},am[3]={},fit[3]={},peel[3]={},fill[3]={},left[3]={},allin[3]={},pf[3]={},kk[3][4]={};
 for(int it=0;it<N;){Pos P;if(!sample(P))continue;int t=(zone(P.k[0])==0)+(zone(P.k[1])==0);if(t==2)continue;it++;n[t]++;
  u64 G=0,Oo=0,Od=0,K=1ull<<P.k[0]|1ull<<P.k[1];
  for(int i=0;i<2;i++)for(int d=0;d<8;d++){int x=P.k[i]%8+dx8[d],y=P.k[i]/8+dy8[d];while(x>=0&&y>=0&&x<8&&y<8){u64 b=1ull<<(y*8+x);if(b&K)break;if(P.occ&b){G|=b;break;}(d<4?Oo:Od)|=b;x+=dx8[d];y+=dy8[d];}}
  u64 NS=KNA[P.k[0]]|KNA[P.k[1]];u64 R0=~(K|G|Oo|Od);if(mode)R0&=~NS;u64 F=P.occ&~G;
  RLres r=RL(R0,24,false);if(!r.ok)continue;cs[t]+=pc(r.R);am[t]+=r.amax;int nm=pc(F&r.R);
  // start window
  bool sw=false;for(auto&w:r.fw){u64 m=WN[w.first].mask&F&r.R;int a=0,b=0,o=0;for(u64 q=m;q;q&=q-1){int s=__builtin_ctzll(q);if((P.b[s]&3)==2){if(DK>>s&1)a++;else b++;}else o++;}if(a+b+o<=6&&a<=4&&b<=4&&(w.second>>TI[a][b][o]&1))sw=true;}
  if(!sw||nm>r.amax)continue;fit[t]++;if(pc(F)<=r.amax)allin[t]++;
  // peel: tail of the parking order is empty
  u64 park=0;int need=min<int>(r.amax,max(pc(F),1));for(int i=0;i<(int)r.ord.size()&&i<need;i++)park|=1ull<<r.ord[i];park=0;u64 E=r.R; u64 todo=~(K|G|Oo|Od|r.R);bool ch=true;
  auto reach=[&](int z,int k,u64 E){u64 stopok=(E&~(k<2?Oo:0)&~((k==0||k==2)?Od:0));if(k==3)stopok=(E|Oo|Od)&~NS;else stopok|=(k==1?Od&~Oo:k==2?Oo&~Od:0);u64 pass=E|Oo|Od;u64 seen=0;vector<int> q={z};while(!q.empty()){int s=q.back();q.pop_back();u64 d=0;if(k==3)d=KNA[s];else for(int e=(k==2?4:0);e<(k==1?4:8);e++){int x=s%8+dx8[e],y=s/8+dy8[e];while(x>=0&&y>=0&&x<8&&y<8){u64 b=1ull<<(y*8+x);if(!(b&pass))break;d|=b;x+=dx8[e];y+=dy8[e];}}d&=stopok&~seen;seen|=d;for(;d;d&=d-1)q.push_back(__builtin_ctzll(d));}return seen;};
  while(ch){ch=false;for(u64 q=todo;q;q&=q-1){int z=__builtin_ctzll(q);bool ok=true;for(int k=0;k<4&&ok;k++)ok=reach(z,k,E)&r.R&~park;if(ok){E|=1ull<<z;todo&=~(1ull<<z);ch=true;}}}
  left[t]+=pc(todo);if(!todo)peel[t]++;
  // fill: every open neighbour of a king can be entered by Q,R,N and a bishop of the right colour coming from the core (own man: may stop on open squares)
  static map<int,int> FK;bool okk[4]={1,1,1,1};int fo=0;bool ok=true;for(u64 q=(Oo|Od)&(KA[P.k[0]]|KA[P.k[1]]);q;q&=q-1){int s=__builtin_ctzll(q);for(int k=0;k<4;k++){ // reverse reach from s with stops anywhere on E, open
     u64 pass=E|Oo|Od,seen=0;vector<int> st2={s};bool f=false;while(!st2.empty()&&!f){int z=st2.back();st2.pop_back();u64 d=0;if(k==3)d=KNA[z]&pass;else for(int e=(k==2?4:0);e<(k==1?4:8);e++){int x=z%8+dx8[e],y=z/8+dy8[e];while(x>=0&&y>=0&&x<8&&y<8){u64 b=1ull<<(y*8+x);if(!(b&pass))break;d|=b;x+=dx8[e];y+=dy8[e];}}d&=~seen;seen|=d;if(d&r.R&~park)f=true;for(;d;d&=d-1)st2.push_back(__builtin_ctzll(d));}if(!f){ok=false;okk[k]=0;}}}
  if(!todo){pf[t]++;for(int k=0;k<4;k++)kk[t][k]+=okk[k];}
  if(ok&&pc(F)<=r.amax)fill[t]++;}
 for(int t=0;t<2;t++)printf("interior kings %d: n %.0f core %.1f amax %.1f fit %.3f allin %.3f peeled fully %.3f (left %.2f) fill ok %.3f\n",t,n[t],cs[t]/n[t],am[t]/n[t],fit[t]/n[t],allin[t]/n[t],peel[t]/n[t],left[t]/fit[t],fill[t]/n[t]);
 for(int t=0;t<2;t++){printf("fill given fully peeled, kinds Q R B N:");for(int k=0;k<4;k++)printf(" %.3f",kk[t][k]/pf[t]);puts("");}}
