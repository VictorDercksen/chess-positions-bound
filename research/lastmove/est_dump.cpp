// estimates (bound / size) for coloured product-weight schemes, condition L1. usage: est aD bD gD aM bM gM  < fens(plain or not)
#include "dbl.h"
#include "side.h"
Side S;
// tables: bnd[kind][m][E] = max over class vectors of cum/(a^o b^g c^h); kind 0 none,1 forced RQ,2 forced BQ,3 forced N
double T[2][4][16][9];
void build(int side,double a,double b,double c,int omax,int gmax,int hmax,bool forced){
 for(int k=0;k<(forced?4:1);k++)for(int m=0;m<16;m++)for(int E=0;E<9;E++)T[side][k][m][E]=0;
 // enumerate Od,Ol,G (dark), H (light), Fd, Fl
 for(int k=0;k<(forced?4:1);k++){ int om=omax-(k==1),gm=gmax-(k==2),hm=hmax-(k==3);
  Side::V v0=Side::start(); if(k==1)v0=Side::add(v0,8);if(k==2)v0=Side::add(v0,9);if(k==3)v0=Side::add(v0,11);
  int used=k?1:0;Side::V vg=v0;
  for(int g=0;g<=gm;g++){if(g)vg=Side::add(vg,4);Side::V vh=vg;
   for(int h=0;h<=hm&&used+g+h<=15;h++){if(h)vh=Side::add(vh,7);Side::V vo=vh;
    for(int od=0;od<=om&&used+g+h+od<=15;od++){if(od)vo=Side::add(vo,2);Side::V vp=vo;
     for(int ol=0;od+ol<=om&&used+g+h+od+ol<=15;ol++){if(ol)vp=Side::add(vp,3);
      double w=pow(a,od+ol)*pow(b,g)*pow(c,h);Side::V vd=vp;
      for(int fd=0;used+g+h+od+ol+fd<=15;fd++){if(fd)vd=Side::add(vd,0);Side::V vl=vd;
       for(int fl=0;used+g+h+od+ol+fd+fl<=15;fl++){if(fl)vl=Side::add(vl,1);int m=used+g+h+od+ol+fd+fl;Cum cu=Side::cum(vl);for(int E=0;E<9;E++)T[side][k][m][E]=max(T[side][k][m][E],cu[E]/w);}}}}}}}}
double total(const double*A,const double*B,int pM,int pD,int f,int mM,int mD){ // cumulative tables; sum over eM of dA*B(limit)
 int cap=40+f-(2+pM+pD+mM+mD)-pM-pD;double t=0;for(int e=0;e<=8-pM&&e<=cap;e++){double da=A[e]-(e?A[e-1]:0);int lim=min(8-pD,cap-e);if(lim>=0)t+=da*B[lim];}return t;}
int main(int c,char**v){double a[6]={.6,.6,.75,.6,.6,.75};for(int i=0;i<6&&i+1<c;i++)a[i]=atof(v[i+1]);
 build(0,a[0],a[1],a[2],4,4,8,false);build(1,a[3],a[4],a[5],4,4,8,true);
 string b,t,cr,e;double sr=0,sr2=0,srb=0;long n=0,all=0;double mx=0;
 while(cin>>b>>t>>cr>>e){all++;if(cr!="-"||e!="-")continue;Pos p=parse(b,t,cr,e);bool D=p.wtm,M=!D;int kd=findk(p.b,D),km=findk(p.b,M);
  // D officers relative to km
  Cls cd{},cm{};int o=0,g=0,h=0,mM=0,mD=0,pM=0,pD=0;Mat mt=mat(p.b);pM=mt.p[M];pD=mt.p[D];vector<int> kl(64,0);
  auto dark=[&](int s){return ((s&7)+(s>>3))%2==0;};
  for(int i=0;i<8;i++){int x=(km&7)+KD[i][0],y=(km>>3)+KD[i][1];while(on(x,y)){char ch=p.b[8*y+x];if(ch!='.'){if(own(ch,D)&&low(ch)!='p'&&low(ch)!='k'){kl[8*y+x]=i<4?1:2;(i<4?o:g)++;}break;}x+=KD[i][0];y+=KD[i][1];}}
  int o2=0,g2=0,h2=0,pc=0;
  for(int s=0;s<64;s++){char ch=p.b[s];if(ch=='.'||low(ch)=='k')continue;
   if(low(ch)=='p'){if(own(ch,M)&&abs((s&7)-(kd&7))==1&&(s>>3)==(kd>>3)-(M?1:-1))pc++;continue;}
   if(own(ch,D)){mD++;if(!kl[s]&&isN(s,km)){kl[s]=3;h++;}cd[2*kl[s]+!dark(s)]++;}
   else{mM++;int i,d;ln(kd,s,i,d);int k=0;if(i>=0&&d==1){k=i<4?1:2;(k==1?o2:g2)++;}else if(isN(s,kd)){k=3;h2++;}cm[2*k+!dark(s)]++;}}
  Cum A{},B=S.get(cd);double At[9],Bt[9];
  auto acc=[&](Cls x,double mul){const Cum&q=S.get(x);for(int i=0;i<9;i++)A[i]+=mul*q[i];};
  double w0=pow(a[3],o2)*pow(a[4],g2)*pow(a[5],h2),wd=pow(a[0],o)*pow(a[1],g)*pow(a[2],h);
  for(int i=0;i<9;i++){At[i]=T[1][0][mM][i]*w0;Bt[i]=T[0][0][mD][i]*wd;}
  acc(cm,1);
  if(!pc)for(int k=1;k<4;k++)for(int j=0;j<2;j++)if(cm[2*k+j]){Cls x=cm;double q=x[2*k+j];x[2*k+j]--;x[k==1?8:k==2?9+j:11]++;acc(x,q);double wo=k==1?a[3]:k==2?a[4]:a[5];for(int i=0;i<9;i++)At[i]+=T[1][k][mM][i]*w0/wo*q;}
  {int xd=!dark(km),xm=!dark(kd);printf("%d %d %d %d %d  %d %d %d %d %d %d  %d %d %d %d %d  %d",pM,pD,mt.f,mM,mD,cd[0+xd],cd[0+!xd],cd[2+xd],cd[2+!xd],cd[4]+cd[5],cd[6]+cd[7],cm[0+xm],cm[0+!xm],cm[2]+cm[3],cm[4]+cm[5],cm[6]+cm[7],pc);for(int i=0;i<9;i++)printf(" %.17g",A[i]);for(int i=0;i<9;i++)printf(" %.17g",B[i]);puts("");}double ex=total(&A[0],&B[0],pM,pD,mt.f,mM,mD),bo=total(At,Bt,pM,pD,mt.f,mM,mD);double r=bo/ex;
  n++;sr+=r;sr2+=r*r;mx=max(mx,r);srb+=total(At,&B[0],pM,pD,mt.f,mM,mD)/ex;}
 fprintf(stderr,"plain %ld of %ld  mean bound/size %.4f +- %.4f max %.3f ; M side only %.4f\n",n,all,sr/n,1.96*sqrt((sr2/n-sr/n*sr/n)/n),mx,srb/n);}
