// Monte Carlo: size of class F (28 men, no pawns, no check) by king zones, with skeleton statistics
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;typedef long double ld;
static u64 X[4];static inline u64 rot(u64 a,int k){return a<<k|a>>(64-k);}static inline u64 rn(){u64 r=rot(X[1]*5,7)*9,t=X[1]<<17;X[2]^=X[0];X[3]^=X[1];X[1]^=X[2];X[0]^=X[3];X[2]^=t;X[3]=rot(X[3],45);return r;}
int dx[8]={1,0,-1,0,1,-1,-1,1},dy[8]={0,1,0,-1,1,1,-1,-1};// 0-3 orth 4-7 diag
int kn[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
int main(int c,char**v){long long N=atoll(v[1]);mt19937_64 s0(atoi(v[2]));for(auto&x:X)x=s0();
 double tot=0;map<int,double> Z;map<int,double> G;double sg=0,so=0,sf=0,sfull=0;long long hits=0,hq=0;
 double w=64.0*63;for(int i=0;i<26;i++)w*=(62.0-i)/(i+1);w*=pow(8,26)*2;
 double gs[3][4]={},gn[3]={};
 for(long long it=0;it<N;it++){int b[64];for(int&x:b)x=-1;int ka=rn()&63,kb=rn()&63;if(ka==kb)continue;if(max(abs(ka%8-kb%8),abs(ka/8-kb/8))<2)continue;
  u64 occ=0;int n=0;u64 r=0;int left=0;while(n<26){int s=rn()>>58;if(s==ka||s==kb||occ>>s&1)continue;occ|=1ull<<s;if(!left){r=rn();left=20;}b[s]=r&7;r>>=3;left--;n++;}
  // labels 0..3 white QRBN 4..7 black. white king ka, black kb
  bool ok=true;int K[2]={ka,kb};int g=0,op=0;u64 gm=0,om=0;
  for(int i=0;i<2&&ok;i++){int x=K[i]%8,y=K[i]/8;for(auto&d:kn){int X=x+d[0],Y=y+d[1];if(X>=0&&Y>=0&&X<8&&Y<8&&b[Y*8+X]==(i?3:7)){ok=false;break;}}
   for(int d=0;d<8&&ok;d++){int X=x+dx[d],Y=y+dy[d];while(X>=0&&Y>=0&&X<8&&Y<8){int m=b[Y*8+X];if(m>=0){if((m>>2)!=i&&((m&3)==0||(m&3)==(d<4?1:2)))ok=false;gm|=1ull<<(Y*8+X);break;}om|=1ull<<(Y*8+X);X+=dx[d];Y+=dy[d];}}}
  if(!ok)continue;hq++;int cn[2][5]={},nw=0;for(int s=0;s<64;s++)if(b[s]>=0){int m=b[s],q=m&3,co=m>>2;nw+=!co;int k=q==0?0:q==1?1:q==3?2:3+((s%8+s/8)&1);cn[co][k]++;}
  bool f=nw>=11&&nw<=15;for(int i=0;i<2;i++)f=f&&cn[i][0]>=1&&cn[i][1]>=2&&cn[i][2]>=2&&cn[i][3]>=1&&cn[i][4]>=1;bool f4=cn[0][3]+cn[1][3]<=4&&cn[0][4]+cn[1][4]<=4;
  if(f)sfull++;if(!f||!f4)continue;hits++;auto e=[&](int s){int x=s%8,y=s/8;int p=(x==0||x==7)+(y==0||y==7);return p==2?0:p==1?1:2;};int z1=e(ka),z2=e(kb);if(z1>z2)swap(z1,z2);Z[z1*10+z2]++;
  int t=(z1==2)+(z2==2);gn[t]++;gs[t][0]+=__builtin_popcountll(gm);gs[t][1]+=__builtin_popcountll(om);gs[t][2]+=26-__builtin_popcountll(gm);}
 printf("quiet (any material) %.4g  base material %.4g  F %.4g hits %lld\n",w*hq/N,w*sfull/N,w*hits/N,hits);
 for(auto&z:Z)printf("zones %d (0 corner 1 edge 2 interior): %.4g\n",z.first,w*z.second/N);
 for(int t=0;t<3;t++)printf("interior kings %d: guards %.2f open %.2f free %.2f\n",t,gs[t][0]/gn[t],gs[t][1]/gn[t],gs[t][2]/gn[t]);}
