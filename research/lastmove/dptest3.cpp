#include "dp3.h"
// brute force over all shapes on a small board, straight from the definitions (items listed, statuses summed)
int main(int c,char**v){int F=atoi(v[1]),R=atoi(v[2]),DK=atoi(v[3]);int step=atoi(v[4]);bool dbl=atoi(v[5]);bool ep=c>6&&atoi(v[6])==1;bool fr=c>6&&atoi(v[6])==2;int base=c>7?atoi(v[7]):5;int n=F*R;DP dp(F,R,DK,dbl,8,15,40,0);mt19937 g(5);dp.rshift=8-R;dp.epmode=ep;if(fr){dp.force[0]=1;dp.force[n-1]=2;}uniform_real_distribution<double>U(.3,1.3);double worst=0;int cnt=0;double fin[NFIN]={0};
 for(int a=0;a<n;a++)for(int b=0;b<n;b++){int af=a/R,ar=a%R,bf=b/R,br=b%R;if(max(abs(af-bf),abs(ar-br))<=1)continue;if(fr&&(a==0||a==n-1||b==0||b==n-1))continue;if((cnt++)%step)continue;Wt D{U(g),U(g),U(g),U(g)},M{U(g),U(g),U(g),U(g)};auto res=dp.run(af,ar,bf,br,D,M);
  map<array<int,6>,double> B;dp.setcomp(bf,br+dp.rshift);vector<int> sq;for(int i=0;i<n;i++)if(i!=a&&i!=b)sq.push_back(i);vector<char> bd(n,0);bd[a]='K';bd[b]='k';long tot=1;for(size_t i=0;i<sq.size();i++)tot*=base;
  for(long t=0;t<tot;t++){long q=t;bool ok=true;for(int s:sq){int x=q%base;q/=base;bd[s]=".PpMD"[x];if((x==1||x==2)&&(s%R==0||s%R==R-1)){ok=false;break;}}if(!ok)continue;
   if(fr&&(bd[0]!=77||bd[n-1]!=68))continue;double mult=1;if(ep){mult=0;for(int x=0;x<F;x++)if(R>4&&bd[x*R+1]==46&&bd[x*R+2]==46&&bd[x*R+3]==80)mult+=(x&&bd[(x-1)*R+3]==112)+(x<F-1&&bd[(x+1)*R+3]==112);if(mult==0)continue;}int pM=0,pD=0,mM=0,mD=0,f=0;double w=mult;if(fr){int c1=(n-1)/R+(n-1)%R;w/=((bf+br)&1)?1/M.x:M.x;w/=((c1-af-ar)&1)?1/D.x:D.x;}for(int s=0;s<n;s++){char h=bd[s];pM+=h=='P';pD+=h=='p';if(h=='M'){mM++;w*=((s/R+s%R-bf-br)&1)?1/M.x:M.x;}if(h=='D'){mD++;w*=((s/R+s%R-af-ar)&1)?1/D.x:D.x;}}
   for(int x=0;x<F;x++){int u=0;for(int y=0;y<R;y++){char h=bd[x*R+y];if(h=='P')u++;else if(h=='p'&&u){u--;f++;}}}
   auto at=[&](int x,int y)->char{if(x<0||y<0||x>=F||y>=R)return 0;int q=x*R+y;if(fr&&(q==0||q==n-1))return 88;return bd[q];};
   if(at(af-1,ar+1)=='p'||at(af+1,ar+1)=='p')continue;
   vector<int> I;double all=1;int pc=0;auto wt=[&](int i){return i>=24?0.:i>=16?M.h:(i&7)<4?M.o:M.g;};
   for(int i=0;i<8;i++){for(int k=1;;k++){char h=at(af+k*LD[i][0],ar+k*LD[i][1]);if(!h)break;if(h!='.'){if(h=='D')w*=i<4?D.o:D.g;break;}}
     for(int k=1;k<=DK;k++){char h=at(bf+k*LD[i][0],br+k*LD[i][1]);if(!h)break;if(h!='.'){if(h=='M')I.push_back(i+(k>1?8:0));break;}}
     if(at(af+NDx[i][0],ar+NDx[i][1])=='D')w*=D.h;if(at(bf+NDx[i][0],br+NDx[i][1])=='M')I.push_back(16+i);}
   if(at(bf-1,br-1)=='P')I.push_back(24),pc++;if(at(bf+1,br-1)=='P')I.push_back(25),pc++;(void)all;
   auto rest=[&](int x,int y){double p=1;for(int i:I)if(i!=x&&i!=y)p*=wt(i);return p;};
   array<int,6> k{0,pM,pD,f,mM,mD};auto add=[&](int st,double z){if(z!=0){k[0]=st;B[k]+=w*z;fin[st]+=w*z;}};
   add(S0,rest(-1,-1));for(int i:I)add(i>=24?SP:i>=16?SN:(i&7)<4?SO:SG,rest(i,-1));
   if(dbl)for(size_t i=0;i<I.size();i++)for(size_t j=i+1;j<I.size();j++){int s=dp.comp[I[i]][I[j]];if(s>=0)add(s,rest(I[i],I[j]));}}
  double sB=0,sD=0;for(auto&p:res)for(auto&q:dp.bl)for(int m=0;m<=q.mm;m++)for(int d=0;d<=q.dm;d++)if(dp.valid(q.a,q.b,q.f,m,d)&&(base==5||m+d==0))sD+=p[dp.cell(q.a,q.b,q.f,m,d)];for(auto&e:B){auto&k=e.first;if(!dp.valid(k[1],k[2],k[3],k[4],k[5]))continue;double x=res[k[0]][dp.cell(k[1],k[2],k[3],k[4],k[5])];sB+=e.second;worst=max(worst,fabs(x-e.second)/e.second);}
  worst=max(worst,fabs(sB-sD)/sB);}
 printf("board %dx%d DK=%d doubles=%d pairs tested %d  max relative difference %.2e  status totals:",F,R,DK,dbl,(cnt+step-1)/step,worst);for(double x:fin)printf(" %.3g",x);puts("");}
