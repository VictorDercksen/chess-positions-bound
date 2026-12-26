#include "frc4.hpp"
int main(int argc,char**argv){int useZ=atoi(argv[1]),np=atoi(argv[2]),useG=atoi(argv[3]),N=atoi(argv[4]);int show=argc>5?atoi(argv[5]):0;loadG("gc6.txt");mt19937 rng(5);map<int,int> C;
 int kx[8]={1,2,-1,-2,1,2,-1,-2},ky[8]={2,1,2,1,-2,-1,-2,-1};
 for(int it=0;it<N;){int K[2];u64 F=0,Z=0,G=0;bool bad=false;u64 cap[2];for(int k=0;k<2;k++){int s;do s=rng()%64;while(s%8!=0&&s%8!=7&&s/8!=0&&s/8!=7);K[k]=s;cap[k]=1ull<<s;for(int dx=-1;dx<=1;dx++)for(int dy=-1;dy<=1;dy++){int X=s%8+dx,Y=s/8+dy;if(X<0||Y<0||X>7||Y>7)continue;cap[k]|=1ull<<(Y*8+X);}for(int i=0;i<8;i++){int X=s%8+kx[i],Y=s/8+ky[i];if(X<0||Y<0||X>7||Y>7)continue;Z|=1ull<<(Y*8+X);}
   vector<int> g;for(int dx=-1;dx<=1;dx++)for(int dy=-1;dy<=1;dy++)if(dx||dy){int X=s%8+2*dx,Y=s/8+2*dy;if(X<0||Y<0||X>7||Y>7)continue;g.push_back(Y*8+X);}G|=1ull<<g[rng()%g.size()];}
  if(cap[0]&cap[1])continue;F=cap[0]|cap[1];if(G&F)continue;u64 P=0;for(int i=0;i<np;){int s=8+rng()%48;if((F|G|P)>>s&1)continue;P|=1ull<<s;i++;}
  it++;u64 O=F|P|(useZ?Z:0)|(useG?G:0);int n=28-pc(F)-np;Res r=frc(O,n);C[r.code]++;if(r.code==0&&r.pig)C[100]++;if(r.code==0){int nf=0;for(int t=0;t<64;t++)nf+=__builtin_popcount(r.ext.fl[t]);C[200+min(nf,9)]++;}
  if(show&&r.code){show--;printf("n=%d code %d np %d\n",n,r.code,r.np);for(int y=7;y>=0;y--){for(int x=0;x<8;x++){int s=y*8+x;putchar(F>>s&1?'F':P>>s&1?'P':G>>s&1&&useG?'g':O>>s&1?'z':r.parked>>s&1?'p':r.core>>s&1?'.':r.pocketLeft>>s&1?'X':'o');}puts("");}}}
 for(auto&k:C)printf("code %d: %.4f\n",k.first,k.second/(double)N);printf("clusters %lld\n",NCL);}
