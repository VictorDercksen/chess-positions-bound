// uniform sampler of (class F, kings a1/a8) + rejection to V0; own predicates; MC estimate; writes boards
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <random>
#include <vector>
#include <algorithm>
using namespace std; typedef long double ld;
mt19937_64 g;
int F(int s){return s&7;} int Rk(int s){return s>>3;} bool dark(int s){return (F(s)+Rk(s))%2==0;}
int sq(const char*p){return p[0]-'a'+8*(p[1]-'1');}
char b[64];
char at(int f,int r){return (f<0||r<0||f>7||r>7)?'#':b[8*r+f];}
bool attacked(bool byWhite,int s){ // transcription of Rules.attacked
 auto mk=[&](char c){return byWhite?c:(char)(c+32);}; int f=F(s),r=Rk(s);
 int kd[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}}; for(auto&d:kd)if(at(f+d[0],r+d[1])==mk('N'))return true;
 for(int x=-1;x<2;x++)for(int y=-1;y<2;y++){ if(!x&&!y)continue; if(at(f+x,r+y)==mk('K'))return true; bool ro=!x||!y;
  for(int k=1;k<8;k++){char c=at(f+k*x,r+k*y); if(c=='#')break; if(c=='.')continue; if(c==mk('Q')||c==mk(ro?'R':'B'))return true; break;}} return false;}
bool isV0(){ // assumes class F material and kings placed
 auto W=[&](char c){return c>='A'&&c<='Z';};
 for(int s=0;s<2;s++){ bool own=s==0; const char*nb[2][3]={{"b1","a2","b2"},{"b8","a7","b7"}},*bh[2][3]={{"c1","a3","c3"},{"c8","a6","c6"}},*kn[2][2]={{"b3","c2"},{"b6","c7"}};
  bool tempo=false; for(int i=0;i<3;i++){char c=b[sq(nb[s][i])]; if(c=='.')return false; bool o=W(c)==own; char k=toupper(c); bool diag=i==2;
   bool line=k=='Q'||k==(diag?'B':'R'); if(!o&&line)return false; if(o&&line&&b[sq(bh[s][i])]=='.')tempo=true;}
  if(!tempo)return false; char hn=own?'n':'N'; if(b[sq(kn[s][0])]==hn||b[sq(kn[s][1])]==hn)return false; }
 for(int w=0;w<2;w++){int m=0,d=0,l=0; for(int f=5;f<8;f++)for(int r=4*w;r<4*w+4;r++){char c=b[8*r+f];if(c=='.')continue;m++;if(toupper(c)=='B')(dark(8*r+f)?d:l)++;} if(m<=5&&d<=3&&l<=3)return true;}
 return false;}
int main(int ac,char**av){ long long n=atoll(av[1]); int out=atoi(av[2]); g.seed(atoll(av[3]));
 auto lC=[&](int n,int k)->ld{return (k<0||k>n)?0:roundl(expl(lgammal(n+1)-lgammal(k+1)-lgammal(n-k+1)));};
 struct T{int nw,dw,db,lw,lb;}; vector<T> ts; vector<double> ws; ld tot=0; static ld wd[20]; 
 for(int t=0;t<20;t++){ld s=0;for(int i=1;i<=t;i++)for(int j=2;i+j<=t;j++){int k=t-i-j;if(k>=2)s+=roundl(expl(lgammal(t+1)-lgammal(i+1)-lgammal(j+1)-lgammal(k+1)));}wd[t]=s;}
 for(int nw=12;nw<17;nw++)for(int dw=1;dw<4;dw++)for(int db=1;dw+db<5;db++)for(int lw=1;lw<4;lw++)for(int lb=1;lw+lb<5;lb++){int a=nw-1-dw-lw,c=27-nw-db-lb;if(a<0||c<0)continue;
  ld w=lC(31,dw+db)*lC(dw+db,dw)*lC(31,lw+lb)*lC(lw+lb,lw)*lC(62-dw-db-lw-lb,a+c)*lC(a+c,a)*wd[a]*wd[c]; if(w>0){ts.push_back({nw,dw,db,lw,lb});ws.push_back((double)w);tot+=w;}}
 discrete_distribution<int> D(ws.begin(),ws.end()); long long hit=0,bad=0; int wr=0;
 vector<int> dk,lt; for(int i=0;i<64;i++)if(i!=0&&i!=56)(dark(i)?dk:lt).push_back(i);
 for(long long it=0;it<n;it++){T t=ts[D(g)]; memset(b,'.',64);b[0]='K';b[56]='k';
  auto pick=[&](vector<int>&v,int m){for(int i=0;i<m;i++){int j=i+g()%(v.size()-i);swap(v[i],v[j]);}};
  pick(dk,t.dw+t.db);pick(lt,t.lw+t.lb); for(int i=0;i<t.dw+t.db;i++)b[dk[i]]=i<t.dw?'B':'b'; for(int i=0;i<t.lw+t.lb;i++)b[lt[i]]=i<t.lw?'B':'b';
  vector<int> r; for(int i=0;i<64;i++)if(b[i]=='.')r.push_back(i); int a=t.nw-1-t.dw-t.lw,c=27-t.nw-t.db-t.lb; pick(r,a+c);
  auto word=[&](int m,int*o){while(1){int k[3]={0,0,0};for(int i=0;i<m;i++)k[o[i]=g()%3]++; if(k[0]>=1&&k[1]>=2&&k[2]>=2)return;}};
  int o[40];word(a,o);word(c,o+a); for(int i=0;i<a+c;i++){b[r[i]]=i<a?"QRN"[o[i]]:"qrn"[o[i]];}
  if(!isV0())continue; hit++; if(attacked(false,0)||attacked(true,56)){bad++;fprintf(stderr,"BAD %.64s\n",b);}
  if(wr<out){wr++;printf("%.64s %c\n",b,"wb"[g()%2]);} }
 ld p=(ld)hit/n; fprintf(stderr,"class with kings fixed %.6Le, hits %lld of %lld, ill-formed %lld, V0 est %.5Le +- %.5Le\n",tot,hit,n,bad,2*tot*p,2*tot*sqrtl(p/n)); }
