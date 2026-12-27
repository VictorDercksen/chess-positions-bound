// experiment: for random members of F, from how many windows can the sparse window force its way everywhere (typed windows, adversarial strips)
#include "skel.hpp"
static u64 X[4];static inline u64 rot(u64 a,int k){return a<<k|a>>(64-k);}static inline u64 rn(){u64 r=rot(X[1]*5,7)*9,t=X[1]<<17;X[2]^=X[0];X[3]^=X[1];X[1]^=X[2];X[0]^=X[3];X[2]^=t;X[3]=rot(X[3],45);return r;}
static int zone(int s){int x=s%8,y=s/8;return (x==0||x==7)+(y==0||y==7);}
struct Pos{int b[64],k[2];u64 occ;};
static bool sample(Pos&P){for(int&x:P.b)x=-1;int ka=rn()&63,kb=rn()&63;if(ka==kb||KA[ka]>>kb&1)return false;u64 occ=0;int n=0;while(n<26){int s=rn()>>58;if(s==ka||s==kb||occ>>s&1)continue;occ|=1ull<<s;P.b[s]=rn()&7;n++;}P.occ=occ;P.k[0]=ka;P.k[1]=kb;
 for(int i=0;i<2;i++){for(int s=0;s<64;s++)if(KNA[P.k[i]]>>s&1&&P.b[s]==(i?3:7))return false;for(int d=0;d<8;d++){int x=P.k[i]%8+dx8[d],y=P.k[i]/8+dy8[d];while(x>=0&&y>=0&&x<8&&y<8){int m=P.b[y*8+x];if(m>=0){if((m>>2)!=i&&((m&3)==0||(m&3)==(d<4?1:2)))return false;break;}x+=dx8[d];y+=dy8[d];}}}
 int cn[2][5]={},nw=0;for(int s=0;s<64;s++)if(P.b[s]>=0){int m=P.b[s],q=m&3,co=m>>2;nw+=!co;int k=q==0?0:q==1?1:q==3?2:3+((s%8+s/8)&1);cn[co][k]++;}
 if(nw<11||nw>15)return false;for(int i=0;i<2;i++)if(!(cn[i][0]>=1&&cn[i][1]>=2&&cn[i][2]>=2&&cn[i][3]>=1&&cn[i][4]>=1))return false;return cn[0][3]+cn[1][3]<=4&&cn[0][4]+cn[1][4]<=4;}
static int BM=4;static const int NT=35;
// arc test: from content T in window i (men may be left on U squares of i outside j) to family of j. adversary fills the U squares of j outside i.  need[cls]: a man of class cls must stay in the overlap
static bool arc(const Sys&Y,int i,int j,const array<int,3>&T,u64 Fj,int cls){const WS&a=Y.w[i],&b=Y.w[j];u64 A=a.U&~WN[j].m&~a.zb&~a.zo,I=WN[i].m&WN[j].m&~Y.blk&~a.zb&~a.zo&~b.zb&~b.zo&~Y.open,B=b.U&~WN[i].m;int Ad=pc(A&DK),Al=pc(A&~DK),Id=pc(I&DK),Il=pc(I&~DK),Bd=pc(B&DK),Bl=pc(B&~DK);
 for(int a2=0;a2<=Bd&&a2+T[0]<=4;a2++)for(int b2=0;b2<=Bl&&b2+T[1]<=4;b2++)for(int c2=0;a2+b2+c2<=Bd+Bl;c2++){bool ok=false;
  for(int la=max(0,T[0]-Ad);la<=T[0]&&!ok;la++)for(int lb=max(0,T[1]-Al);lb<=T[1]&&!ok;lb++)for(int lc=0;lc<=T[2]&&!ok;lc++){if(T[0]-la+T[1]-lb+T[2]-lc>Ad+Al)continue;if(la>Id||lb>Il||la+lb+lc>Id+Il)continue;if(cls>=0&&(cls==0?la:cls==1?lb:lc)==0)continue;if(la+lb+lc+a2+b2+c2>KM||la+a2>4||lb+b2>4)continue;if(Fj>>TI[la+a2][lb+b2][lc+c2]&1)ok=true;}
  if(!ok)return false;}
 return true;}
int main(int c,char**v){int N=atoi(v[1]);u64 sd=atoi(v[2]);BM=atoi(v[3]);mt19937_64 s0(sd);for(auto&x:X)x=s0();initb();double cov[3]={},cnt[3]={},full[3]={},st[3]={};
 for(int it=0;it<N;){Pos P;if(!sample(P))continue;it++;int t=(zone(P.k[0])==0)+(zone(P.k[1])==0);Skel S=skel(P.k[0],P.k[1],P.occ);Sys Y=mksys(S,BM);int n=WN.size();
  // player's graph: arcs i->j that are fine for ALL contents of the current family and every carried class; families shrink to contents with at least one way to every ... (greatest fixpoint on a chosen component)
  vector<u64> F(n,0);vector<char> bad(n,0);
  for(int i=0;i<n;i++)if(Y.w[i].in){F[i]=Y.w[i].F.f;}
  // digraph on windows with family = full family limited to total <= q
  vector<vector<int>> E(n);
  auto lim=[&](u64 f,int q){u64 r=0;for(size_t t=0;t<TR.size();t++)if(TR[t][0]+TR[t][1]+TR[t][2]<=q&&f>>t&1)r|=1ull<<t;return r;};(void)lim;
  // fixpoint: remove T from F[i] when no neighbour accepts it
  auto accept=[&](int i,int j,const array<int,3>&T){for(int cl=0;cl<3;cl++)if(T[cl]&&!arc(Y,i,j,T,F[j],cl))return false;if(!T[0]&&!T[1]&&!T[2])return arc(Y,i,j,T,F[j],-1);return true;};
  auto zfree=[&](int i,int j){return !((Y.w[j].zb|Y.w[j].zo)&Y.w[j].U&~WN[i].m);};
  bool ch=true;while(ch){ch=false;for(int i=0;i<n;i++)if(F[i])for(size_t t=0;t<TR.size();t++)if(F[i]>>t&1){bool ok=false;for(int j:NB[i])if(F[j]&&zfree(i,j)&&accept(i,j,TR[t])){ok=true;break;}if(!ok){F[i]&=~(1ull<<t);ch=true;}}}
  // arcs valid for all T of F[i]
  for(int i=0;i<n;i++)if(F[i])for(int j:NB[i])if(F[j]&&zfree(i,j)){bool ok=true;for(size_t t=0;ok&&t<TR.size();t++)if(F[i]>>t&1&&!accept(i,j,TR[t]))ok=false;if(ok)E[i].push_back(j);}
  // start windows of p, best coverage
  double best=0;bool any=false;int bl=0;for(int i=0;i<n;i++)if(F[i]){int d=0,l=0,o=0;bool z=false;for(int s=0;s<64;s++)if(WN[i].m>>s&1&&P.b[s]>=0&&!(S.G>>s&1)){int k=P.b[s]&3;if(k==2){if(DK>>s&1)d++;else l++;if(Y.w[i].zb>>s&1)z=true;}else{o++;if(Y.w[i].zo>>s&1)z=true;}}
    if(z||d+l+o>KM||d>4||l>4||!(F[i]>>TI[d][l][o]&1))continue;any=true;vector<char> vis(n,0);vector<int> q={i};vis[i]=1;u64 m=0;while(!q.empty()){int x=q.back();q.pop_back();m|=WN[x].m;for(int j:E[x])if(!vis[j]){vis[j]=1;q.push_back(j);}}
    u64 all=~Y.blk;double f=pc(m&all)/(double)pc(all);if(f>best){best=f;bl=pc((S.O[0]|S.O[1]|S.D[0]|S.D[1])&(KA[P.k[0]]|KA[P.k[1]])&~m);}}
  cnt[t]++;cov[t]+=best;full[t]+=any&&bl==0&&best>.8;st[t]+=any;if(it<=12)printf("t%d best %.2f neighbours missed %d start %d patterns %zu\n",t,best,bl,any,FM.size()),fflush(stdout);}
 for(int t=0;t<3;t++)printf("interior %d: n %.0f start %.2f mean coverage %.3f good %.3f\n",t,cnt[t],st[t]/cnt[t],cov[t]/cnt[t],full[t]/cnt[t]);printf("patterns %zu\n",FM.size());}
