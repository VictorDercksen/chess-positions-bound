// Colour-blind officers: exact number N(u) of colourings and letterings of an uncoloured shape u (at most one checker near D's king),
// for bench positions in K+L1. Output per position: tuple n a b cap, pc, flags, N. Then structured class vectors for the same tuples.
#include <bits/stdc++.h>
using namespace std;
static const int DX[8]={1,-1,0,0,1,1,-1,-1},DY[8]={0,0,1,-1,1,-1,1,-1},NX[8]={1,2,-1,-2,1,2,-1,-2},NY[8]={2,1,2,1,-2,-1,-2,-1};
struct V{int n,a,b,cap,pc;array<unsigned char,32> c;}; // class = colour*16 + kmflag*4 + kdflag ; flag 0 none 1 orth 2 diag 3 knight
// letter states of one side: q r n d l -> 72, excess separately
static int nx[72][5];static bool ex_[72][5]; // letter 0 N 1 R 2 Q 3 Bdark 4 Blight
static void init(){for(int s=0;s<72;s++){int l=s%2,d=s/2%2,n=s/4%3,r=s/12%3,q=s/36;auto id=[](int q,int r,int n,int d,int l){return (((q*3+r)*3+n)*2+d)*2+l;};
  nx[s][0]=n<2?id(q,r,n+1,d,l):s;ex_[s][0]=n>=2;nx[s][1]=r<2?id(q,r+1,n,d,l):s;ex_[s][1]=r>=2;nx[s][2]=q<1?id(1,r,n,d,l):s;ex_[s][2]=q>=1;nx[s][3]=!d?id(q,r,n,1,l):s;ex_[s][3]=d;nx[s][4]=!l?id(q,r,n,d,1):s;ex_[s][4]=l;}}
static double count(const V&v){int A=9-v.a,B=9-v.b;if(v.pc>1)return 0;static vector<double> X,Y;size_t Z=2*72*A*72*B;X.assign(Z,0);auto ix=[&](int ch,int s,int e,int t,int g){return (size_t)((((ch*72+s)*A+e)*72+t)*B+g);};X[ix(v.pc,0,0,0,0)]=1;
 for(int k=0;k<32;k++)for(int z=0;z<v.c[k];z++){int col=k/16,fm=k/4%4,fd=k%4;auto att=[&](int L,int f){return f==1?(L==1||L==2):f==2?(L>=2):f==3?L==0:false;};Y.assign(Z,0);
  for(int ch=0;ch<2;ch++)for(int s=0;s<72;s++)for(int e=0;e<A;e++)for(int t=0;t<72;t++){double*x=&X[ix(ch,s,e,t,0)];bool any=false;for(int g=0;g<B&&!any;g++)any=x[g]!=0;if(!any)continue;
   for(int L=0;L<5;L++){if((L==3&&col)||(L==4&&!col))continue;
    if(!att(L,fm)){int t2=nx[t][L],de=ex_[t][L];double*y=&Y[ix(ch,s,e,t2,0)];for(int g=0;g+de<B;g++)if(e+g+de<=v.cap)y[g+de]+=x[g];}
    bool c=att(L,fd);if(c&&ch)continue;int e2=e+ex_[s][L];if(e2<A){double*y=&Y[ix(c?1:ch,nx[s][L],e2,t,0)];for(int g=0;g<B;g++)if(e2+g<=v.cap)y[g]+=x[g];}}}
  X.swap(Y);}
 double r=0;for(double x:X)r+=x;return r;}
