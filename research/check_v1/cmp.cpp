#include "my.hpp"
void w_init(const char*);int w_member(const int*);int w_symm(int,int);
int main(int ac,char**av){initg();load("../lower/classV1.txt");w_init("../lower/classV1.txt");mt19937_64 R(7);
 // map my symmetry numbers to the order of the author's
 int ord[8];for(int g=0;g<8;g++)for(int h=0;h<8;h++){bool e=true;for(int s=0;s<64;s++)if(symsq(h,s)!=w_symm(s,g))e=false;if(e)ord[g]=h;}
 auto mine=[&](const int*bd,int&anyfit){if(!classF(bd))return -1;int kw=-1,kb=-1;for(int s=0;s<64;s++){if(bd[s]==5)kw=s;if(bd[s]==13)kb=s;}int first=-2;anyfit=0;for(int i=0;i<8;i++)for(int cs=0;cs<2;cs++){int g=ord[i];int a=symsq(g,cs?kb:kw),b=symsq(g,cs?kw:kb);if(!isStart(a,b))continue;int o[64];transform(bd,g,cs,o);int cid=-1;int r=memNorm(o,a,b,&cid);int v=r==1?cid:-1;if(v>=0)anyfit++;if(first==-2)first=v;}return first<0?-1:first;};
 FILE*f=fopen("mem.txt","r");char l[200];long tot=0,dis=0,mm=0,uniq=0,ex=0;while(fgets(l,200,f)){int b0[64];for(int s=0;s<64;s++)b0[s]=strchr(".QRBNK...qrbnk",l[s])-".QRBNK...qrbnk";
  for(int k=0;k<60;k++){int b[64];memcpy(b,b0,sizeof b);int t=k<3?0:1+R()%4;for(int i=0;i<t;i++){int u=R()&63,v=R()&63;if(R()%4==0&&b[u]&&(b[u]&7)!=5){static const int kd[8]={1,2,3,4,9,10,11,12};b[u]=kd[R()&7];}else swap(b[u],b[v]);}
   int g=R()&7,cs=R()&1,o[64];transform(b,g,cs,o);int any;int m=mine(o,any);int h[64];for(int s=0;s<64;s++){int x=o[s];static const int kk[6]={0,0,1,2,3,0};h[s]=!x?-1:(x&7)==5?(x>>3?101:100):kk[x&7]+(x>>3)*4;}
   int a=w_member(h);if(a<0)a=-1;tot++;if(m>=0)mm++;if(a!=m){dis++;if(dis<10)printf("DIFF mine %d author %d\n",m,a);}if(m<0&&any)ex++;if(k==0&&m<0)uniq++;}}
 printf("tested %ld members(mine) %ld disagreements %ld; not a member by the first symmetry but by another: %ld; dumped members lost: %ld\n",tot,mm,dis,ex,uniq);}
