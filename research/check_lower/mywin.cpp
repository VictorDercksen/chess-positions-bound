// own window table. window = 3 rows x 4 cols, square i = 4*r+c, colour dark iff (r+c) even. mask = blocked squares (<=4).
// content (q,r,n,d,l). For each: union-find over all placements of distinguishable men; largest component G.
// properties: P0 >1/2 of all; P1 each man/square >1/2; P2 each border strip and partial placement on strip >1/2 of completions; P3 each square empty >1/2; FULL: connected
#include <cstdio>
#include <vector>
#include <cstring>
#include <cstdlib>
using namespace std;
static int uf[2985984], cntc[2985984]; static int fnd(int x){while(uf[x]!=x){uf[x]=uf[uf[x]];x=uf[x];}return x;}
static int A[4826809],B[4826809];
int main(int ac,char**av){ int only=ac>1?atoi(av[1]):-1;
 int p12[7]={1,12,144,1728,20736,248832,2985984}, p13[8]={1,13,169,2197,28561,371293,4826809,0};
 auto ref=[&](int m,bool v,bool h){int o=0;for(int i=0;i<12;i++)if(m>>i&1){int r=i/4,c=i%4;if(v)r=2-r;if(h)c=3-c;o|=1<<(4*r+c);}return o;};
 int strips[4]={0x00F,0xF00,0x111,0x888};
 vector<int> tch;
 for(int mask=0;mask<4096;mask++){ if(__builtin_popcount(mask)>4)continue; if(only>=0&&mask!=only)continue;
  if(ref(mask,1,0)<mask||ref(mask,0,1)<mask||ref(mask,1,1)<mask)continue;
  for(int m=1;m<=6;m++)for(int q=0;q<=m;q++)for(int r=0;q+r<=m;r++)for(int n=0;q+r+n<=m;n++)for(int d=0;q+r+n+d<=m;d++){int l=m-q-r-n-d; if(d>4||l>4)continue;
   char k[6];int t=0;for(int i=0;i<q;i++)k[t++]='Q';for(int i=0;i<r;i++)k[t++]='R';for(int i=0;i<n;i++)k[t++]='N';for(int i=0;i<d;i++)k[t++]='D';for(int i=0;i<l;i++)k[t++]='L';
   // enumerate
   static vector<int> st; st.clear(); int pos[6]; 
   auto okc=[&](int i,int s){ if(mask>>s&1)return false; bool dk=((s/4+s%4)&1)==0; if(k[i]=='D')return dk; if(k[i]=='L')return !dk; return true;};
   struct Rec{ static void go(int i,int m,int occ,int idx,int*p12,decltype(okc)&ok,vector<int>&st){ if(i==m){st.push_back(idx);return;} for(int s=0;s<12;s++)if(!(occ>>s&1)&&ok(i,s))go(i+1,m,occ|1<<s,idx+s*p12[i],p12,ok,st);} };
   Rec::go(0,m,0,0,p12,okc,st);
   if(st.empty()){printf("%d %d %d %d %d %d 0 - \n",mask,q,r,n,d,l);continue;}
   for(int x:st)uf[x]=x,cntc[x]=0;
   static const int dr[8]={0,0,1,-1,1,1,-1,-1},dc[8]={1,-1,0,0,1,-1,1,-1}; static const int kn[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
   for(int x:st){int y=x,occ=mask;for(int i=0;i<m;i++){pos[i]=y%12;y/=12;occ|=1<<pos[i];}
    int rx=fnd(x);
    for(int i=0;i<m;i++){int r0=pos[i]/4,c0=pos[i]%4; auto link=[&](int s){int z=x+(s-pos[i])*p12[i]; if(z<x)return; int a=fnd(z);if(a!=rx){ if(a<rx){uf[rx]=a;rx=a;}else uf[a]=rx;}};
     if(k[i]=='N'){for(auto&e:kn){int a=r0+e[0],b=c0+e[1];if(a<0||b<0||a>2||b>3)continue;int s=4*a+b;if(!(occ>>s&1))link(s);}}
     else{int lo=0,hi=8;if(k[i]=='R')hi=4;if(k[i]=='D'||k[i]=='L')lo=4; for(int e=lo;e<hi;e++){int a=r0+dr[e],b=c0+dc[e];while(a>=0&&b>=0&&a<3&&b<4){int s=4*a+b;if(occ>>s&1)break;link(s);a+=dr[e];b+=dc[e];}}}
    }}
   int best=-1;for(int x:st){int a=fnd(x);uf[x]=a;if(++cntc[a]>(best<0?0:cntc[best]))best=a;}
   long long T=st.size(),G=cntc[best]; int P0=2*G>T;
   int P1=1,P3=1; static int c1[6][12][2]; static int c3[12][2]; memset(c1,0,sizeof c1);memset(c3,0,sizeof c3);
   for(int x:st){int y=x,occ=mask;bool g=uf[x]==best;for(int i=0;i<m;i++){int s=y%12;y/=12;occ|=1<<s;c1[i][s][0]++;c1[i][s][1]+=g;} for(int s=0;s<12;s++)if(!(occ>>s&1)){c3[s][0]++;c3[s][1]+=g;}}
   for(int i=0;i<m;i++)for(int s=0;s<12;s++)if(c1[i][s][0]&&2*c1[i][s][1]<=c1[i][s][0])P1=0;
   int p3m=0; for(int s=0;s<12;s++)if(c3[s][0]&&2*c3[s][1]<=c3[s][0])P3=0,p3m|=1<<s;
   int P2=0; for(int e=0;e<4;e++){tch.clear();int S=strips[e];bool ok=true;for(int x:st){int y=x,key=0;for(int i=0;i<m;i++){int s=y%12;y/=12;key+=((S>>s&1)?s:12)*p13[i];} if(!A[key])tch.push_back(key);A[key]++;B[key]+=uf[x]==best;}
     for(int z:tch){if(2*B[z]<=A[z])ok=false;A[z]=B[z]=0;} if(ok)P2|=1<<e;}
   printf("%d %d %d %d %d %d %lld %lld %d%d %d %d%d\n",mask,q,r,n,d,l,T,G,P0,P1,P2,P3,(int)(G==T));
  } fflush(stdout);}
}
