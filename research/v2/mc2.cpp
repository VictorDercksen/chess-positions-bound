#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;
static u64 X[4];static inline u64 rot(u64 a,int k){return a<<k|a>>(64-k);}static inline u64 rn(){u64 r=rot(X[1]*5,7)*9,t=X[1]<<17;X[2]^=X[0];X[3]^=X[1];X[1]^=X[2];X[0]^=X[3];X[2]^=t;X[3]=rot(X[3],45);return r;}
int dx[8]={1,0,-1,0,1,-1,-1,1},dy[8]={0,1,0,-1,1,1,-1,-1};int kn[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
int symm(int s,int g){int x=s%8,y=s/8;if(g&1)x=7-x;if(g&2)y=7-y;if(g&4)swap(x,y);return y*8+x;}
int main(int c,char**v){long long N=atoll(v[1]);mt19937_64 s0(atoi(v[2]));for(auto&x:X)x=s0();double w=64.0*63;for(int i=0;i<26;i++)w*=(62.0-i)/(i+1);w*=pow(8,26)*2/N;
 string V1="a1g1 a1h1 a1h2 a1h4 a1h5 a1h7 a1h8 b1h2 b1h4 b1h5 b1h7 b1b8 b1d8 b1e8 b1g8 d1h5 ";
 map<int,double> D,B;double v1=0;map<string,double> pairs;
 for(long long it=0;it<N;it++){int b[64];int ka=rn()&63,kb=rn()&63;if(ka==kb)continue;int ch=max(abs(ka%8-kb%8),abs(ka/8-kb/8));if(ch<2)continue;for(int&x:b)x=-1;u64 occ=0;int n=0;while(n<26){u64 r=rn();for(int q=0;q<6&&n<26;q++,r>>=9){int s=r&63;if(s==ka||s==kb||occ>>s&1)continue;occ|=1ull<<s;b[s]=r>>6&7;n++;}}
  bool ok=true;int K[2]={ka,kb};for(int i=0;i<2&&ok;i++){int x=K[i]%8,y=K[i]/8;for(int d=0;d<8&&ok;d++){int X=x+dx[d],Y=y+dy[d];while(X>=0&&Y>=0&&X<8&&Y<8){int m=b[Y*8+X];if(m>=0){if((m>>2)!=i&&((m&3)==0||(m&3)==(d<4?1:2)))ok=false;break;}X+=dx[d];Y+=dy[d];}}for(auto&d:kn){int X=x+d[0],Y=y+d[1];if(X>=0&&Y>=0&&X<8&&Y<8&&b[Y*8+X]==(i?3:7)){ok=false;break;}}}
  if(!ok)continue;int cn[2][5]={},nw=0;for(int s=0;s<64;s++)if(b[s]>=0){int m=b[s],q=m&3,co=m>>2;nw+=!co;cn[co][q==0?0:q==1?1:q==3?2:3+((s%8+s/8)&1)]++;}
  if(nw<11||nw>15)continue;bool f=true;for(int i=0;i<2;i++)f=f&&cn[i][0]>=1&&cn[i][1]>=2&&cn[i][2]>=2&&cn[i][3]>=1&&cn[i][4]>=1;if(!f)continue;
  int mb=max(cn[0][3]+cn[1][3],cn[0][4]+cn[1][4]);B[mb]+=w;if(mb>4)continue;auto e=[&](int s){int x=s%8,y=s/8;return (x==0||x==7||y==0||y==7)?0:1;};int t=e(ka)+e(kb);D[t*10+ch]+=w;
  int best=1<<20;for(int g=0;g<8;g++)for(int s=0;s<2;s++){int p=symm(ka,g),q=symm(kb,g);if(s)swap(p,q);best=min(best,p*64+q);}int p=best/64,q=best%64;char z[8];sprintf(z,"%c%d%c%d",'a'+p%8,p/8+1,'a'+q%8,q/8+1);pairs[z]+=w;}
 for(auto&d:D)printf("interior %d distance %d: %.3g\n",d.first/10,d.first%10,d.second);double cum=0;for(auto&b:B){cum+=b.second;printf("max bishops on one colour <= %d: %.3g\n",b.first,cum);}
 vector<pair<double,string>> L;for(auto&p:pairs)L.push_back({p.second,p.first});sort(L.rbegin(),L.rend());printf("classes %zu\n",L.size());double c2=0;for(size_t i=0;i<L.size()&&i<60;i++){c2+=L[i].first;printf("%s %.3g (%.3g) ",L[i].second.c_str(),L[i].first,c2);}puts("");
 // V1 classes: normalise them the same way
 istringstream is(V1);string t;double s=0;while(is>>t){int a=(t[1]-'1')*8+t[0]-'a',b=(t[3]-'1')*8+t[2]-'a';int best=1<<20;for(int g=0;g<8;g++)for(int u=0;u<2;u++){int p=symm(a,g),q=symm(b,g);if(u)swap(p,q);best=min(best,p*64+q);}int p=best/64,q=best%64;char z[8];sprintf(z,"%c%d%c%d",'a'+p%8,p/8+1,'a'+q%8,q/8+1);s+=pairs[z];}printf("V1 king classes %.3g\n",s);}
