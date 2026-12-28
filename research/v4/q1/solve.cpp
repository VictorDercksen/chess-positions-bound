// how many random members of F (k pawns 0: any king pair) reach a closed corner state by quiet moves without check: annealing, strictly alternating
#include "sa.hpp"
static mt19937_64 g;static int B[64],K[2];
static inline bool attacked(int i){int k=K[i];for(int e=0;e<8;e++)for(int j=0;j<RL_[k][e];j++){int q=RAYS[k][e][j];if(q==K[1-i]){if(j==0)return true;break;}if(B[q]>=0){int m=B[q];if((m>>2)!=i&&((m&3)==0||(m&3)==(e<4?1:2)))return true;break;}}for(u64 q=KNA[k];q;q&=q-1)if(B[lz(q)]==(1-i)*4+3)return true;return false;}
static int CP[8][2]={{0,56},{56,0},{7,63},{63,7},{0,7},{7,0},{56,63},{63,56}};
static int ds(int a,int b){return max(abs(a%8-b%8),abs(a/8-b/8));}
static double cost(int t){double c=0;for(int i=0;i<2;i++){int d=ds(K[i],CP[t][i]);c+=3*d;for(u64 q=KA[K[i]];q;q&=q-1){int z=lz(q);if(B[z]<0)c+=d==0?1:.15;}}return c;}
int main(int ac,char**av){ini();int N=atoi(av[1]);g.seed(atoi(av[2]));long MX=atol(av[3]);map<pair<int,int>,array<int,2>> H;double sumst=0;int ns=0;
 for(int it=0;it<N;){K[0]=g()&63;K[1]=g()&63;if(ds(K[0],K[1])<2)continue;for(int&x:B)x=-1;int n=0;while(n<26){int s=g()&63;if(s==K[0]||s==K[1]||B[s]>=0)continue;B[s]=g()&7;n++;}
  int cn[2][5]={},nw=0;for(int s=0;s<64;s++)if(B[s]>=0){int m=B[s],q=m&3,co=m>>2;nw+=!co;cn[co][q==0?0:q==1?1:q==3?2:3+((s%8+s/8)&1)]++;}if(nw<11||nw>15)continue;bool bad=false;for(int i=0;i<2;i++)if(cn[i][0]<1||cn[i][1]<2||cn[i][2]<2||cn[i][3]<1||cn[i][4]<1)bad=true;if(bad||cn[0][3]+cn[1][3]>4||cn[0][4]+cn[1][4]>4||attacked(0)||attacked(1))continue;
  it++;int B0[64],K0[2]={K[0],K[1]};memcpy(B0,B,sizeof B);int in=0;for(int i=0;i<2;i++){int x=K[i]%8,y=K[i]/8;in+=x&&x<7&&y&&y<7;}int d0=min(ds(K[0],K[1]),4);bool ok=false;long st=0;
  for(int tr=0;tr<8&&!ok;tr++){memcpy(B,B0,sizeof B);K[0]=K0[0];K[1]=K0[1];vector<pair<double,int>> o;for(int t=0;t<8;t++)o.push_back({cost(t)+(g()%100)*.01,t});sort(o.begin(),o.end());int t=o[tr%4].second,sd=g()&1;double c=cost(t);
   for(long s=0;s<MX&&!ok;s++){st++;double T=.6*(1-(double)s/MX)+.12;bool done=false;for(int y=0;y<400&&!done;y++){int z=g()&63;if(z==K[sd]){if((g()&3)==0)continue;int e=g()&7;if(!RL_[z][e])continue;int w=RAYS[z][e][0];if(B[w]>=0||w==K[1-sd])continue;K[sd]=w;if(!attacked(sd)&&!attacked(1-sd)){double c2=cost(t);if(c2<=c||exp((c-c2)/T)>(g()%1000000)*1e-6){c=c2;done=true;continue;}}K[sd]=z;continue;}
      if(B[z]<0||(B[z]>>2)!=sd)continue;int m=B[z],k=m&3,w;if(k==3){int c8=g()&7,x=z%8+KNw[c8][0],yy=z/8+KNw[c8][1];if(x<0||yy<0||x>7||yy>7)continue;w=yy*8+x;}else{int e=k==0?g()&7:k==1?g()&3:4+(g()&3);if(!RL_[z][e])continue;int j=g()%RL_[z][e];bool fr=true;for(int i=0;i<j;i++){int q=RAYS[z][e][i];if(B[q]>=0||q==K[0]||q==K[1])fr=false;}if(!fr)continue;w=RAYS[z][e][j];}
      if(B[w]>=0||w==K[0]||w==K[1])continue;B[z]=-1;B[w]=m;if(!attacked(0)&&!attacked(1)){double c2=cost(t);if(c2<=c||exp((c-c2)/T)>(g()%1000000)*1e-6){c=c2;done=true;continue;}}B[w]=-1;B[z]=m;}
     if(!done&&s<3&&s==0){/*stuck side at start*/}
     sd^=1;if(c<1e-9)ok=true;}}
  H[{in,d0}][ok]++;if(ok)sumst+=st,ns++;if(!ok&&av[4])  {string r;for(int y=7;y>=0;y--){for(int x=0;x<8;x++){int s=y*8+x;r+=s==K0[0]?'K':s==K0[1]?'k':B0[s]<0?'.':"QRBNqrbn"[B0[s]];}r+='/';}cout<<r<<"\n";}}
 for(auto&h:H)printf("kings inside %d distance %d%s: solved %d of %d\n",h.first.first,h.first.second,h.first.second==4?"+":"",h.second[1],h.second[0]+h.second[1]);printf("mean plies %.0f\n",sumst/max(ns,1));}
