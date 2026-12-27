// executable definition of V3a: test of one position.  let[s]: -1 empty, else colour*4+kind
#pragma once
#define NOMAIN
#include "cnt3.cpp"
struct MRes{bool ok;string why;u64 F,seen,R0;int w[2],nw,which;SkelRes r;};
static bool material(const int let[64],bool wp){int c[2][5]={{0}};int n=0;for(int s=0;s<64;s++)if(let[s]>=0){n++;int k=let[s]&3;c[let[s]>>2][k==2?(DARK>>s&1?2:4):k]++;}if(n!=25)return false;for(int i=0;i<2;i++)if(!(c[i][0]>=1&&c[i][1]>=2&&c[i][3]>=2&&c[i][2]>=1&&c[i][4]>=1))return false;if(c[0][2]+c[1][2]>4||c[0][4]+c[1][4]>4)return false;int nw=1+wp+c[0][0]+c[0][1]+c[0][2]+c[0][3]+c[0][4];if(nw<12||nw>16)return false;int h=wp?1:0;if((wp?nw==16:nw==12)&&c[h][2]==3&&c[h][4]==3)return false;return true;}
// window content allowed (counts only)
static bool wclass(const int let[64],int w){int q[2]={0,0},d=0,l=0,o=0,n=0;FOR(z,WM[w])if(let[z]>=0){n++;int k=let[z]&3;if(k==2)(DARK>>z&1?d:l)++;else{q[let[z]>>2]++;if(k!=3)o++;}}return n<=6&&d<=2&&l<=2&&q[0]&&q[1]&&o;}
static MRes member(const Tr&q,const int let[64],int smax){MRes m;m.ok=false;int a=q.a,b=q.b,x=q.x,K[2]={a,b};if(!material(let,true)){m.why="material";return m;}
  for(int i=0;i<2;i++)FOR(z,KNA[K[i]])if(let[z]==(1-i)*4+3){m.why="check";return m;}auto L=lines(a,b,x);u64 seen=0,F=0;int sum=0;for(auto&l:L){int j=0;for(;j<l.m;j++){int z=RY[K[l.i]][l.e][j];if(let[z]>=0){int k=let[z]&3;if((let[z]>>2)!=l.i&&(k==0||(l.e<4?k==1:k==2))){m.why="check";return m;}if(!(F>>z&1))sum+=j;F|=bb(z);break;}seen|=bb(z);}if(j==l.m)sum+=l.m;}
  m.F=F;m.seen=seen;if(sum>smax){m.why="lines too long";return m;}if(!skelTest(q,seen,F,L,m.r)){m.why="skeleton";return m;}FOR(z,m.r.E)if(let[z]>=0){m.why="locked square";return m;}Sig s;setth(s,q,m.r);
  for(int c=0;c<2;c++){int N=0,Q=0,B[2]={0,0},q4=0,b4[2]={0,0};for(int z=0;z<64;z++)if(let[z]>=0&&(let[z]>>2)==c){int k=let[z]&3,lt=!(DARK>>z&1);if(!(F>>z&1)){if(k==3)N++;else if(k==2)B[lt]++;else Q++;}if(!((KA[K[1-c]]|q.lam)&F&bb(z))){if(k==2)b4[lt]++;else q4++;}}
    const Th&t=s.t[c];if(N<t.c1||Q<t.c2||N+Q<t.o+max(0,t.d-B[0])+max(0,t.l-B[1])+t.r||b4[0]<1||b4[1]<1||q4<t.nd[(min(b4[0],3)-1)*3+min(b4[1],3)-1]+t.r4){m.why="men at hand";return m;}}
  m.R0=m.r.R0&~m.r.E;m.nw=twowindows(m.R0,m.w);m.which=-1;for(int i=0;i<m.nw;i++)if(wclass(let,m.w[i])){m.which=i;break;}if(m.which<0){m.why="window";return m;}m.ok=true;return m;}
