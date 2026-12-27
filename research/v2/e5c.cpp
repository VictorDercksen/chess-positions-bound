// experiment 5: as e4, with peeling of the other squares into R before closing
#define main main_
#include "e2.cpp"
#undef main
static u64 WM[200];static int nWM=0;static vector<int> LK[200];
static inline u64 slide(int k,int s,u64 pass){u64 d=0;if(k==3)return KNA[s];for(int e=(k==2?4:0);e<(k==1?4:8);e++){int x=s%8+dx8[e],y=s/8+dy8[e];while(x>=0&&y>=0&&x<8&&y<8){u64 b=1ull<<(y*8+x);if(!(b&pass))break;d|=b;x+=dx8[e];y+=dy8[e];}}return d;}
static u64 flood(int k,u64 from,u64 pass,u64 stop){u64 seen=from,fr=from;while(fr){int s=__builtin_ctzll(fr);fr&=fr-1;u64 d=slide(k,s,pass)&stop&~seen;seen|=d;fr|=d;}return seen;}
struct Ry{int i,d,s,o2;};
int main(int c,char**v){int N=atoi(v[1]);mt19937_64 s0(atoi(v[2]));for(auto&x:X)x=s0();ini();int ovl=9;int slack=atoi(v[3]);
 for(int rot=0;rot<2;rot++){int W=rot?3:4,H=rot?4:3;for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){u64 m=0;for(int i=0;i<W;i++)for(int j=0;j<H;j++)m|=1ull<<((y+j)*8+x+i);WM[nWM++]=m;}}
 for(int i=0;i<nWM;i++)for(int j=0;j<nWM;j++)if(i!=j&&pc(WM[i]&WM[j])>=ovl)LK[i].push_back(j);
 double n[3]={},st[3]={},sz[3]={},np[3]={},ok4[3]={},okk[3][4]={},okc[3]={},oks[3]={},full[3]={};
 for(int it=0;it<N;){Pos P;if(!sample(P))continue;int t=(zone(P.k[0])==0)+(zone(P.k[1])==0);it++;n[t]++;
  u64 G=0,O[2]={},D[2]={},K=1ull<<P.k[0]|1ull<<P.k[1];vector<Ry> q;
  for(int i=0;i<2;i++)for(int d=0;d<8;d++){int x=P.k[i]%8+dx8[d],y=P.k[i]/8+dy8[d],l=0,g=0,sq[8];while(x>=0&&y>=0&&x<8&&y<8){u64 b=1ull<<(y*8+x);if(b&K)break;l++;sq[l]=y*8+x;if(P.occ&b){G|=b;g=l;break;}(d<4?O:D)[i]|=b;x+=dx8[d];y+=dy8[d];}if(g?g>=3:l>=3)q.push_back({i,d,sq[1],sq[2]});}
  u64 op=O[0]|O[1]|D[0]|D[1],NS=KNA[P.k[0]]|KNA[P.k[1]],M=~(K|G|op|NS);u64 oo=O[0]|O[1],od=D[0]|D[1];
  vector<char> fr(nWM,0),vis(nWM,0);for(int i=0;i<nWM;i++)if(!(WM[i]&~M))fr[i]=1;u64 R=0;
  for(int i=0;i<nWM;i++)if(fr[i]&&!vis[i]){u64 Q=0;bool start=false;vector<int> S={i};vis[i]=1;while(!S.empty()){int w=S.back();S.pop_back();Q|=WM[w];int cn=0,b0=0,b1=0;for(u64 m=WM[w]&P.occ;m;m&=m-1){int s=__builtin_ctzll(m);cn++;if((P.b[s]&3)==2){if(DK>>s&1)b0++;else b1++;}}if(cn<=5&&b0<=3&&b1<=3)start=true;for(int j:LK[w])if(fr[j]&&!vis[j]){vis[j]=1;S.push_back(j);}}if(start&&pc(Q)>pc(R))R=Q;}
  if(!R)continue;st[t]++;sz[t]+=pc(R);
  // peel
  u64 E=R,todo=~(K|G|op|R);bool ch=true;int cnt=pc(P.occ&R);while(ch){ch=false;for(u64 m=todo;m;m&=m-1){int z=__builtin_ctzll(m);bool ok=true;for(int k=0;k<4&&ok;k++){u64 stop=k==3?(E|op)&~NS:(E|op)&~(k<2?oo:0)&~(k==0||k==2?od:0);ok=flood(k,1ull<<z,E|op,stop)&R;}if(ok){if(P.occ>>z&1){if(cnt>=pc(R)-slack)continue;cnt++;}E|=1ull<<z;todo&=~(1ull<<z);ch=true;}}}
  np[t]+=pc(todo&P.occ);full[t]+=!todo;
  u64 oa[2]={O[0]|D[0],O[1]|D[1]};
  auto clos=[&](int k0,int k1){vector<Ry> left=q;u64 pass=E|op;while(!left.empty()){bool prog=false;for(size_t z=0;z<left.size();z++){Ry r=left[z];int i=r.i;bool all=true;u64 comm=~0ull;for(int k=k0;k<k1&&all;k++){u64 forb=(k<2?O[1-i]:0)|((k==0||k==2)?D[1-i]:0);if(k==3)forb=KNA[P.k[1-i]];u64 s=flood(k,R,pass,(E|oa[i])&~forb&pass)&(1ull<<r.s|1ull<<r.o2);if(k==2&&r.d>=4&&k1-k0>1)continue;if(k==2&&k1-k0>1){if(!s)all=false;continue;}if(!s)all=false;comm&=s;}if(!all||!comm)continue;u64 b=comm>>r.s&1?1ull<<r.s:1ull<<r.o2;pass&=~b;left.erase(left.begin()+z);prog=true;break;}if(!prog)return false;}return true;};
  for(int k=0;k<4;k++)okk[t][k]+=clos(k,k+1);bool a=clos(0,4);ok4[t]+=a;
  if(a){int na=0,nb=0;for(auto&r:q)(r.i?nb:na)++;int sn[2]={};for(u64 m=E&P.occ;m;m&=m-1){int s=__builtin_ctzll(m);if((P.b[s]&3)!=2)sn[P.b[s]>>2]++;}oks[t]+=sn[0]>=na&&sn[1]>=nb;int bd=0,bl=0;for(u64 m=E&P.occ;m;m&=m-1){int z=__builtin_ctzll(m);if((P.b[z]&3)==2){if(DK>>z&1)bd++;else bl++;}}static double cc[3][8];static double tt[3];int q=max(bd,bl);tt[t]++;for(int i=q;i<8;i++)cc[t][i]++;if(((int)tt[t])%400==0){printf("int %d cap<=2 %.3f cap<=3 %.3f cap<=4 %.3f\n",t,cc[t][2]/tt[t],cc[t][3]/tt[t],cc[t][4]/tt[t]);}}}
 for(int t=0;t<3;t++)if(n[t])printf("interior %d: start %.3f |R| %.1f unpeeled men %.2f fully peeled %.3f; closable Q %.3f R %.3f B %.3f N %.3f all kinds %.3f, with supply %.3f\n",t,st[t]/n[t],sz[t]/st[t],np[t]/st[t],full[t]/n[t],okk[t][0]/n[t],okk[t][1]/n[t],okk[t][2]/n[t],okk[t][3]/n[t],ok4[t]/n[t],oks[t]/n[t]);}
