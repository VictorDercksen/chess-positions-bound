// brute.cpp: N(u) from the definitions on the 8x8 board (all 8^n colourings and letterings, attacks by scanning the board) against
//  (1) the class formula with real colours (cnt.hpp, independent program of the joint track; Ex::eval when no officer has two flags), (2) Nbar, (3) c*weight.
#include "cnt.hpp"
#include "exact.hpp"
int main(int c,char**v){init();mt19937_64 g(atoi(v[1]));int NS=atoi(v[2]);Tab T;Ex X;X.initC();auto R=[&](int k){return (int)(g()%k);};
 map<array<int,4>,double> ct;{ifstream f("tabA.txt");string l;while(getline(f,l)){stringstream s(l);int n,a,b,k;double z;s>>n>>a>>b>>k>>z;ct[{n,a,b,k}]=z;}}
 long eq=0,eqx=0,le=0,lc=0,bad=0,fail=0,close_=0,dbl=0,bite=0,seen2=0;double mx=0,mxc=0;map<int,int> hn;
 vector<vector<double>> UU[12][2];for(int n=0;n<=9;n++)for(int pc=0;pc<2;pc++){T.build(n,pc);UU[n][pc]=T.U;}
 for(int it=0;it<NS;it++){int n=it%60==0?7:R(7);bool zone=R(3)>0;char B[64];memset(B,0,64);int km=R(64),kd;do kd=R(64);while(max(abs(km/8-kd/8),abs(km%8-kd%8))<2||(R(2)&&max(abs(km/8-kd/8),abs(km%8-kd%8))>2));B[km]='K';B[kd]='k';
  auto nr=[&](int s,int k){int a=abs(s/8-k/8),b=abs(s%8-k%8);return max(a,b)<=2;};
  for(int i=0,m=R(5);i<m;i++){int s;do s=R(64);while(B[s]||s%8==0||s%8==7);char q=R(2)?'P':'p';if(q=='p'&&abs(s/8-km/8)==1&&s%8==km%8+1)continue;B[s]=q;} // no black pawn may attack M's king (such shapes are not counted)
  vector<int> sq;while((int)sq.size()<n){int s=R(64);if(B[s]||(zone&&!nr(s,kd)&&!nr(s,km)&&R(6)))continue;B[s]='o';sq.push_back(s);}
  int cap=R(6),a=8-R(cap+2>8?9:cap+2),b=8-R(cap+2>8?9:cap+2); // limits chosen so that they cut
  static const int dx[8]={1,-1,0,0,1,1,-1,-1},dy[8]={0,0,1,-1,1,-1,1,-1},nx_[8]={1,2,-1,-2,1,2,-1,-2},ny_[8]={2,1,2,1,-2,-1,-2,-1};
  // definition: enumerate. colour M: upper case
  long N=0;string L="NRQBnrqb";long tot=1L<<(3*n);auto on=[](int f,int r){return f>=0&&r>=0&&f<8&&r<8;};
  for(long z=0;z<tot;z++){int q[2][5]={};for(int i=0;i<n;i++){char h=L[z>>(3*i)&7];B[sq[i]]=h;int s=h>='a';char u=toupper(h);int dk=(sq[i]/8+sq[i]%8)%2==0;q[s][u=='N'?0:u=='R'?1:u=='Q'?2:dk?3:4]++;}
   int e[2];for(int s=0;s<2;s++)e[s]=max(q[s][0]-2,0)+max(q[s][1]-2,0)+max(q[s][2]-1,0)+max(q[s][3]-1,0)+max(q[s][4]-1,0);if(e[0]>8-a||e[1]>8-b||e[0]+e[1]>cap)continue;
   bool ok=true;for(int d=0;d<8&&ok;d++){for(int j=1;;j++){int f=km/8+j*dx[d],r=km%8+j*dy[d];if(!on(f,r))break;char h=B[f*8+r];if(!h)continue;if(h=='q'||h==(d<4?'r':'b'))ok=false;break;}int f=km/8+nx_[d],r=km%8+ny_[d];if(on(f,r)&&B[f*8+r]=='n')ok=false;}
   if(!ok)continue;int ch=0;for(int d=0;d<8;d++){int f=kd/8+dx[d],r=kd%8+dy[d];if(on(f,r)){char h=B[f*8+r];if(h=='Q'||h==(d<4?'R':'B')||(h=='P'&&d>=4&&dy[d]==-1))ch++;}f=kd/8+nx_[d];r=kd%8+ny_[d];if(on(f,r)&&B[f*8+r]=='N')ch++;}if(ch<=1)N++;}
  for(int s:sq)B[s]='o';
  int fm[64]={0},fd[64]={0};for(int k=0;k<8;k++){for(int j=1;;j++){int f=km/8+j*dx[k],r=km%8+j*dy[k];if(!on(f,r))break;if(B[f*8+r]){if(B[f*8+r]=='o')fm[f*8+r]=k<4?1:2;break;}}int f=km/8+nx_[k],r=km%8+ny_[k];if(on(f,r)&&B[f*8+r]=='o')fm[f*8+r]=3;f=kd/8+dx[k];r=kd%8+dy[k];if(on(f,r)&&B[f*8+r]=='o')fd[f*8+r]=k<4?1:2;f=kd/8+nx_[k];r=kd%8+ny_[k];if(on(f,r)&&B[f*8+r]=='o')fd[f*8+r]=3;}
  V q{};q.n=n;q.a=a;q.b=b;q.cap=cap;for(int f=-1;f<2;f+=2)if(on(kd/8+f,kd%8-1)&&B[(kd/8+f)*8+kd%8-1]=='P')q.pc++;
  int x[3]={0},y[3]={0},D=0,od=0;int cM=(km/8+km%8)&1,cD=(kd/8+kd%8)&1,Fc[2]={0,0};
  for(int s:sq){int col=(s/8+s%8)&1;q.c[col*16+fm[s]*4+fd[s]]++;if(fd[s])x[fd[s]-1]++;if(fm[s])y[fm[s]-1]++;if(fd[s]&&fm[s])D++;if(!fd[s]&&!fm[s])Fc[col!=cM]++;if(fm[s]==1&&col==cM)od++;}
  double C=count(q);hn[n]++;if(max(abs(km/8-kd/8),abs(km%8-kd%8))==2)close_++;if(D)dbl++;if(D)seen2++;if(N<tot)bite++;
  if(C==(double)N)eq++;else{fail++;printf("class formula differs: %ld %g\n",N,C);}
  if(q.pc<2){int p=x[0]+x[1]+x[2],Q=y[0]+y[1]+y[2];
   if(!D){auto Pr=X.pre({x[0],x[1],x[2]},q.pc,cM==cD);double E=X.eval(Pr,od,y[0]-od,y[1],y[2],Fc[0],Fc[1],n,a,b,cap);if(E==(double)N)eqx++;else{fail++;printf("Ex differs %ld %g\n",N,E);}}
   if(p+Q<=n){T.U.swap(UU[n][q.pc]);vector<double> M;T.get(a,b,cap,M);T.U.swap(UU[n][q.pc]);double z=M[(x[0]*45+x[1]*9+x[2])*225+y[0]*45+y[1]*9+y[2]];if(N>z){fail++;printf("Nbar too small\n");}else le++;if(z>0)mx=max(mx,N/z);}else bad++;}
 }
 printf("%d shapes: class formula equal %ld, coloured evaluator equal %ld, N<=Nbar %ld (largest N/Nbar %.3f), more doubles than free %ld, FAILURES %ld\n kings at distance 2: %ld, with an officer seen by both kings: %ld, conditions cut: %ld ; n:",NS,eq,eqx,le,mx,bad,fail,close_,dbl,bite);for(auto&h:hn)printf(" %d:%d",h.first,h.second);printf("\n");
 // large n: bench positions with exact N of the joint track
 long ok2=0,no2=0;ifstream f("../joint/blind.txt");string l;while(getline(f,l)){stringstream s(l);char t;int n,a,b,cp,pc,o,g_,h,o2,g2,h2;double N;s>>t>>n>>a>>b>>cp>>pc>>o>>g_>>h>>o2>>g2>>h2>>N;double W=pow(.75,o+g_)*pow(.875,h)*pow(29/32.,o2+g2)*pow(61/64.,h2)*pow(.875,pc);double r=N/(ct[{n,a,b,cp}]*W);mxc=max(mxc,r);(r<=1?ok2:no2)++;}
 printf("blind.txt (n 20 to 26, exact N): N <= c*weight %ld times, violated %ld times, largest ratio %.4f\n",ok2,no2,mxc);}
