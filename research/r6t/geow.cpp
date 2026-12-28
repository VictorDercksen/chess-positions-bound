// constants and weights by the geometry of the kings (number of lines and knight squares on the board). Colour-free Table A; averages over bench positions of S1. arg DK
#include "nx.hpp"
#include "table.hpp"
struct Sm{int n,a,b,cap,pc,tm,td;int idx;double w,N;int dbl;};
static int typ(int s){int f=s/8,r=s%8;f=min(f,7-f);r=min(r,7-r);if(f>r)swap(f,r);if(f==0)return r==0?0:r==1?1:2;if(f==1)return r==1?3:4;return 5;}
static const int TO[6]={2,3,3,4,4,4},TG[6]={1,2,2,4,4,4},TH[6]={2,3,4,4,6,8};
int main(int ac,char**av){int DK=atoi(av[1]);NX X;KAuto KA(1,5,true);vector<Sm> V;double w;string l,b,t,cr,ep;ifstream in("../../bench/public.txt");
 while(in>>w>>l>>b>>t>>cr>>ep){if(cr!="-"||ep!="-")continue;bool wt=t=="w";char B[64],L[64];memset(B,'.',64);memset(L,'.',64);int y=7,x=0;for(char ch:b){if(ch=='/'){y--;x=0;continue;}if(isdigit(ch)){x+=ch-'0';continue;}int yy=wt?7-y:y;bool M=(isupper(ch)!=0)!=wt;char q=tolower(ch);int s=x*8+yy;L[s]=M?toupper(q):q;B[s]=q=='k'?(M?'K':'k'):q=='p'?(M?'P':'p'):'o';x++;}
  Shape u;if(!mkShape(B,DK,KA,u))continue;int mf=u.km>>3,mr=u.km&7,df=u.kd>>3,dr=u.kd&7;bool bad=false;auto at=[&](int x,int y)->char{return x<0||y<0||x>7||y>7?0:L[x*8+y];};
  for(int k=0;k<8;k++){if(at(mf+NDX[k],mr+NDY[k])=='n')bad=true;for(int j=1;;j++){char h=at(mf+j*LDx[k],mr+j*LDy[k]);if(!h)break;if(h!='.'){if(h=='q'||h==(k<4?'r':'b'))bad=true;break;}}}if(bad)continue;
  int e[2]={0,0};for(int s=0;s<2;s++){int cc[5]={0};for(int q=0;q<64;q++){char h=L[q];if(h=='.'||(isupper(h)!=0)!=(s==0))continue;h=tolower(h);if(h=='q')cc[0]++;if(h=='r')cc[1]++;if(h=='n')cc[2]++;if(h=='b')cc[3+((q/8+q%8)&1)]++;}e[s]=max(cc[0]-1,0)+max(cc[1]-2,0)+max(cc[2]-2,0)+max(cc[3]-1,0)+max(cc[4]-1,0);}
  if(e[0]>8-u.a||e[1]>8-u.b||e[0]+e[1]>u.cap)continue;int ns=u.pc;for(int k=0;k<8;k++){ns+=at(df+NDX[k],dr+NDY[k])=='N';for(int j=1;j<=DK;j++){char h=at(df+j*LDx[k],dr+j*LDy[k]);if(!h)break;if(h!='.'){ns+=h=='Q'||h==(k<4?'R':'B');break;}}}if(ns>1)continue;
  double R[4];X.eval(u,R);int c[2][4]={{0}};int d=0;for(auto&o:u.off)c[0][o[1]]++,c[1][o[2]]++,d+=o[1]&&o[2];V.push_back({u.n,u.a,u.b,u.cap,u.pc,typ(u.km),typ(u.kd),(c[1][1]*45+c[1][2]*9+c[1][3])*225+c[0][1]*45+c[0][2]*9+c[0][3],w,R[0]+R[1],d});}
 double T=0;for(auto&s:V)T+=s.w;fprintf(stderr,"%zu samples\n",V.size());static Tab B;map<array<int,4>,int> id;map<array<int,4>,double> tw;for(auto&s:V)tw[{s.n,s.a,s.b,s.cap}]+=s.w;vector<vector<float>> N;int cn=-1;for(auto&k:tw){if(k.first[0]!=cn){cn=k.first[0];B.build(cn,0);}vector<double> z;B.get(k.first[1],k.first[2],k.first[3],z);id[k.first]=N.size();N.emplace_back(z.begin(),z.end());}

 if(!getenv("CF")){FILE*o=fopen("/home/claude/r3/tracks/tableT6/ex/exg.bin","rb");int h[4];vector<float> g(50625);int k=0;while(fread(h,4,4,o)==4&&fread(g.data(),4,50625,o)==50625){auto q=id.find({h[0],h[1],h[2],h[3]});if(q!=id.end()){N[q->second]=g;k++;}}fclose(o);fprintf(stderr,"exact tables %d of %zu\n",k,N.size());}
  vector<array<int,6>> cl(50625);for(int j=0;j<50625;j++){auto x=B.ogh[j/225],y=B.ogh[j%225];cl[j]={y[0],y[1],y[2],x[0],x[1],x[2]};}
 double tot=0,tot0=0,totg=0;vector<double> base={.75,.75,.875,.875,.875,.9375};
 // global constants with the base weights
 auto cons=[&](const vector<double>&w,const vector<int>&ids,int t){double pw[6][9];for(int i=0;i<6;i++){pw[i][0]=1;for(int j=1;j<9;j++)pw[i][j]=pw[i][j-1]/w[i];}double m=0;const float*q=&N[t][0];for(int j:ids){auto&c=cl[j];double r=q[j]*pw[0][c[0]]*pw[1][c[1]]*pw[2][c[2]]*pw[3][c[3]]*pw[4][c[4]]*pw[5][c[5]];if(r>m)m=r;}return m;};

 auto okm=[&](int j,int t){auto&c=cl[j];return c[0]<=TO[t]&&c[1]<=TG[t]&&c[2]<=TH[t];};auto okd=[&](int j,int t){auto&c=cl[j];return c[3]<=TO[t]&&c[4]<=TG[t]&&c[5]<=TH[t];};
 int GM[6]={0,1,1,2,2,2};if(getenv("FINE"))for(int i=0;i<6;i++)GM[i]=i;int ng=getenv("FINE")?6:3;
 // value for all types: weights wm[tm], wd[td]
 vector<vector<Sm>> S(36);for(auto&x:V)S[x.tm*6+x.td].push_back(x);
 static const double D0[6][2]={{.92,.96},{.905,.945},{.89,.945},{.875,.93},{.86,.923},{.86,.93}};
 // machine constants: c_type(tuple) <= F(group,td,n) * cM(tuple): basis = type (inner tm 5, td 2 or 4) as in the fit
 auto full=[&](vector<array<double,3>>&wm,vector<array<double,3>>&wd,int onlytm,int onlytd,double*parts){double z=0;for(int tm=0;tm<6;tm++)for(int td=0;td<6;td++){if(onlytm>=0&&tm!=onlytm)continue;if(onlytd>=0&&td!=onlytd)continue;auto&G=S[tm*6+td];if(G.empty())continue;
   double pw[6][9];for(int i=0;i<6;i++){pw[i][0]=1;double w=i<3?wm[tm][i]:wd[td][i-3];for(int j=1;j<9;j++)pw[i][j]=pw[i][j-1]*w;}
   static vector<int> ids;static vector<float> iw;ids.clear();iw.clear();int lim=5;/* group limits: largest type of the group */ if(GM[tm]!=tm||ng==3)lim=GM[tm]==0?0:GM[tm]==1?2:5;else lim=tm;
   for(int j=0;j<50625;j++)if(okm(j,lim)&&okd(j,td)){auto&c=cl[j];ids.push_back(j);iw.push_back(1/(pw[0][c[0]]*pw[1][c[1]]*pw[2][c[2]]*pw[3][c[3]]*pw[4][c[4]]*pw[5][c[5]]));}
   map<int,double> c;double y=0;for(auto&x:G){int t=id[{x.n,x.a,x.b,x.cap}];auto it=c.find(t);if(it==c.end()){float m=0;const float*q=&N[t][0];for(size_t k=0;k<ids.size();k++)m=max(m,q[ids[k]]*iw[k]);it=c.emplace(t,m).first;}auto&e=cl[x.idx];double w=1;for(int i=0;i<6;i++)w*=pw[i][e[i]];y+=x.w*it->second*w/x.N;}
   z+=y;if(parts)parts[tm*6+td]=y;}return z;};
 vector<array<double,3>> wm(6,{.75,.75,.875}),wd(6);for(int d=0;d<6;d++)wd[d]={D0[d][0],D0[d][0],D0[d][1]};
 double e0=full(wm,wd,-1,-1,0);printf("present weights: loss %.5f\n",e0/T);fflush(stdout);
 bool og=getenv("OG")!=0;
 for(double h:{.02,.01,.005})for(int r=0;r<2;r++){
  for(int side=0;side<2;side++)for(int t=0;t<6;t++){auto&w=side?wd[t]:wm[t];double be=full(wm,wd,side?-1:t,side?t:-1,0);vector<array<double,3>> DD=og?vector<array<double,3>>{{1,1,.5},{1,1,0},{0,0,1},{1,0,0},{0,1,0}}:vector<array<double,3>>{{1,1,.5},{1,1,0},{0,0,1}};
    for(auto&D:DD)for(int sg=-1;sg<2;sg+=2)for(int rep=0;rep<4;rep++){auto o=w;for(int i=0;i<3;i++)w[i]+=sg*h*D[i];double z=full(wm,wd,side?-1:t,side?t:-1,0);if(z<be*(1-1e-5))be=z;else{w=o;break;}}}
  printf("h %.3f round %d loss %.5f\n",h,r,full(wm,wd,-1,-1,0)/T);fflush(stdout);}
 for(int t=0;t<6;t++)printf("type %d  M %.3f %.3f %.3f   D %.3f %.3f %.3f\n",t,wm[t][0],wm[t][1],wm[t][2],wd[t][0],wd[t][1],wd[t][2]);
}
