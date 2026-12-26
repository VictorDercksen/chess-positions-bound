// lower estimate of the best possible c: hill climbing over all class vectors (32 classes, exact count)
#include "cnt.hpp"
int main(int c,char**v){init();double w[5];for(int i=0;i<5;i++)w[i]=atof(v[1+i]);int n,a,b,cap;double P;double tot=0;
 while(cin>>n>>a>>b>>cap>>P){double best=0;V bv{};for(int pc=0;pc<2;pc++)for(int col=0;col<2;col++){V q{};q.n=n;q.a=a;q.b=b;q.cap=cap;q.pc=pc;
   auto cls=[&](int color,int fm,int fd){return color*16+fm*4+fd;};
   // start: 3 orth, 1 diag at km ; 2 orth 1 diag at kd ; rest balanced. km colour 0, kd colour col
   q.c[cls(0,1,0)]=1;q.c[cls(1,1,0)]=1;q.c[cls(0,2,0)]=1;q.c[cls(1-col,0,1)]=1;q.c[cls(col,0,2)]=1;int left=n-5;q.c[0]+=left/2;q.c[16]+=left-left/2;
   auto val=[&](const V&x){double W=pc?w[4]:1;for(int k=0;k<32;k++){int m=k/4%4,d=k%4;for(int z=0;z<x.c[k];z++)W*=(m==0?1:m==3?w[1]:w[0])*(d==0?1:d==3?w[3]:w[2]);}return count(x)/W;};
   auto lim=[&](const V&x){int s[8]={0};for(int k=0;k<32;k++){int m=k/4%4,d=k%4;s[m]+=x.c[k];s[4+d]+=x.c[k];}return s[1]<=4&&s[2]<=4&&s[3]<=8&&s[5]<=4&&s[6]<=4&&s[7]<=8;};
   double cur=val(q);vector<int> ks{0,16,cls(0,1,0),cls(1,1,0),cls(0,2,0),cls(1,3,0),cls(1-col,0,1),cls(col,0,2),cls(1-col,0,3)};
   for(bool ch=true;ch;){ch=false;double b2=cur;V bq=q;for(int x:ks)if(q.c[x])for(int y:ks)if(x!=y){V z=q;z.c[x]--;z.c[y]++;if(!lim(z))continue;double t=val(z);if(t>b2*1.0000001)b2=t,bq=z,ch=true;}q=bq;cur=b2;}
   if(cur>best)best=cur,bv=q;}
  tot+=4*P*best;printf("%d %d %d %d %.6e pc %d :",n,a,b,cap,best,bv.pc);for(int k=0;k<32;k++)if(bv.c[k])printf(" %d%d%d:%d",k/16,k/4%4,k%4,bv.c[k]);printf("  part %.5e cum %.5e\n",4*P*best,tot);fflush(stdout);}}
