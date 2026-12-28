// expected size of the planned class.  usage: samp5 k draws seed [pathcap]
// k pawns, at most one per file pair; class F material; quiet.  conditions: closed state exists (typed regions), start region with an allowed window, closing (tidy) works, men at hand, path to a corner node with pawns at home
#include "eng6.hpp"
struct Ev{int c,km,lt;u64 av;};
static mt19937_64 g;static int let[64];
static bool winok(u64 W,int cap){int q[2]={0,0},d=0,l=0,o=0,n=0;FOR(z,W)if(let[z]>=0){n++;int k=let[z]&3;if(k==2)(DARK>>z&1?d:l)++;else{q[let[z]>>2]++;if(k!=3)o++;}}return n<=cap&&d<=2&&l<=2&&q[0]&&q[1]&&o;}
struct Nd{int a,b;u64 w,p;bool operator<(const Nd&o)const{return tie(a,b,w,p)<tie(o.a,o.b,o.w,o.p);}};
static map<Nd,pair<bool,St>> CL;static bool nodeS(const Nd&n,St&S){auto it=CL.find(n);if(it==CL.end()){if(CL.size()>20000)CL.clear();St T;bool g=closed(T,n.a,n.b,n.w,n.p);if(g)purge(T);it=CL.emplace(n,make_pair(g,T)).first;}S=it->second.second;T0=26-pc(n.w|n.p);return it->second.first;}
static int GD[2][4096];static void rdg(){ifstream f(string("gd6_")+(getenv("MC")?getenv("MC"):"")+".txt");for(int i=0;i<4096;i++)f>>GD[0][i]>>GD[1][i];}
static int hh(const Nd&n){int i=n.a*64+n.b;int s=min(GD[0][i],GD[1][i]);if(s==99)s=20+dist(n.a,0)+dist(n.b,56);FOR(z,n.w)s+=z/8-1;FOR(z,n.p)s+=6-z/8;return s;}
static map<Nd,int> PATHC;// memo of finished searches (start nodes)
static int path(const Nd&s,int cap,int need[4]){ // best first; returns 1 found, 0 exhausted, -1 cap
  struct Q{int h;Nd n;array<signed char,4> d;bool operator<(const Q&o)const{return h>o.h;}};priority_queue<Q> q;set<Nd> seen;q.push({hh(s),s,{0,0,0,0}});seen.insert(s);int ex=0;while(!q.empty()){auto t=q.top();q.pop();if(hh(t.n)==0){for(int i=0;i<4;i++)need[i]=t.d[i];return 1;}if(++ex>cap)return -1;St S;if(!nodeS(t.n,S))continue;
   auto go=[&](const St&T){Nd m{T.K[0],T.K[1],T.P[0],T.P[1]};if(seen.insert(m).second){auto d=t.d;d[0]=max<int>(d[0],NEEDT[0]);d[1]=max<int>(d[1],NEEDT[1]);d[2]=max<int>(d[2],NEEDI[0]);d[3]=max<int>(d[3],NEEDI[1]);q.push({2*hh(m)+(int)(max(d[0],d[1])>8?2:0),m,d});}};
   for(int i=0;i<2;i++)FOR(u,KA[S.K[i]]){Nd m=t.n;(i?m.b:m.a)=u;if(seen.count(m)||dist(u,S.K[1-i])<2)continue;St T;NEEDT[0]=NEEDT[1]=NEEDI[0]=NEEDI[1]=0;if(kingstep(S,i,u,T,40,2500))go(T);}
   for(int c=0;c<2;c++)FOR(x,S.P[c]){int y=x+(c?8:-8);if(y<8||y>55)continue;St T;NEEDT[0]=NEEDT[1]=NEEDI[0]=NEEDI[1]=0;if(pawnback(S,c,x,T,2500))go(T);}}
  return 0;}
int main(int ac,char**av){ini();rdg();int k=atoi(av[1]);long n=atol(av[2]);g.seed(atoi(av[3])*100+k);int cap=ac>4?atoi(av[4]):40;
 double ck[5]={1,4,6,4,1};double tot=64.*63*ck[k]*pow(24,k)*2*exp(lgamma(63-k)-lgamma(27-k)-lgamma(37))*pow(8,26-k);map<string,array<long,3>> C;auto t0=chrono::steady_clock::now();
 map<string,long> F;
 for(long t=0;t<n;t++){int K[2]={(int)(g()&63),0};do K[1]=g()&63;while(K[1]==K[0]);u64 P[2]={0,0};int pp[4]={0,1,2,3};shuffle(pp,pp+4,g);for(int i=0;i<k;i++)P[g()&1]|=bb((1+g()%6)*8+pp[i]*2+(g()&1));u64 pw=P[0]|P[1];if(pw>>K[0]&1||pw>>K[1]&1)continue;u64 occ=pw|bb(K[0])|bb(K[1]);int sqs[62],m=0;for(int s=0;s<64;s++)if(!(occ>>s&1))sqs[m++]=s;
  memset(let,-1,sizeof let);int ct[2][5]={{0}};for(int e=0;e<26-k;e++){int j=e+g()%(m-e);swap(sqs[e],sqs[j]);int v=g()&7;let[sqs[e]]=v;ct[v>>2][(v&3)==2?(DARK>>sqs[e]&1?2:4):v&3]++;}
  bool ok=true;for(int i=0;i<2;i++)ok&=ct[i][0]>=1&&ct[i][1]>=2&&ct[i][3]>=2&&ct[i][2]>=1&&ct[i][4]>=1;ok&=ct[0][2]+ct[1][2]<=4&&ct[0][4]+ct[1][4]<=4;int nw=1+pc(P[0]);for(int j=0;j<5;j++)nw+=ct[0][j];if(!ok||nw<12||nw>16)continue;
  St S;memset(&S,0,sizeof S);S.K[0]=K[0];S.K[1]=K[1];S.P[0]=P[0];S.P[1]=P[1];T0=26-k;if(!pawnok(S)||dist(K[0],K[1])<2)continue;u64 fm=0,seen=0;bool chk=false;for(int i=0;i<2;i++){FOR(z,KNA[K[i]])if(let[z]==(1-i)*4+3)chk=true;for(int e=0;e<8;e++)for(int j=0;j<RL[K[i]][e];j++){int z=RY[K[i]][e][j];if(z==K[1-i]||(pw>>z&1))break;if(let[z]>=0){int q=let[z]&3;if((let[z]>>2)!=i&&(q==0||(e<4?q==1:q==2)))chk=true;fm|=bb(z);break;}seen|=bb(z);}}if(chk)continue;
  auto ed=[](int s){int x=s%8,y=s/8;return x==0||x==7||y==0||y==7;};int cl=!ed(K[0])+!ed(K[1]);auto add=[&](const char*s){C[s][cl]++;};add("0 class F");
  // closed node
  Nd nd{K[0],K[1],P[0],P[1]};St N;if(!nodeS(nd,N)){F["closed state has no room"]++;continue;}add("1 closed state");
  // start: skeleton knowledge only
  u64 all=~(S.kk()|S.pw()|seen);S.O=all;S.mb=all&~fm;FOR(z,all){S.id[z]=255;for(int i=0;i<2;i++){if(KNA[K[i]]>>z&1)S.id[z]&=~cls(1-i,8);}}
  for(int i=0;i<2;i++)for(int e=0;e<8;e++)for(int j=0;j<RL[K[i]][e];j++){int z=RY[K[i]][e][j];if((S.kk()|S.pw())>>z&1)break;if(fm>>z&1){S.id[z]&=~ATT(i,e<4);break;}}
  S.kp=0;S.nR=0;if(!regrow(S)){F["no region at start"]++;continue;}u64 R0=S.R;int nr=0;FOR(z,R0)nr+=let[z]>=0;S.nR=nr;S.ct=0;add("2 start region");{static map<int,int> H;static int tot=0;H[ucells(S,R0)-9-nr]++;if(++tot==400){int c=0;for(auto&h:H){c+=h.second;fprintf(stderr,"%d:%d ",h.first,h.second);}fprintf(stderr,"\n");}}
  bool w5=false,w6=false;for(int i=0;i<nWM;i++)if(!(WM[i]&~R0)){if(winok(WM[i],5))w5=true;if(winok(WM[i],5))w6=true;}if(!w6){F["no window with allowed content"]++;continue;}add("3 window content");
  // closing with several choices
  static double tcl=0;static long ncl=0;auto tt0=clock();St T;bool cg=false;for(int tr=0;tr<3&&!cg;tr++){T=S;FREE_=tr==0?3:tr==1?0:6;NEEDT[0]=NEEDT[1]=NEEDI[0]=NEEDI[1]=0;BUDGET=20000;cg=tidy(T);}FREE_=3;tcl+=clock()-tt0;if(++ncl%50==0)fprintf(stderr,"closing test %.2f ms\n",tcl/1e3/ncl);if(!cg){F["closing fails"]++;if(ac>5&&F["closing fails"]%atoi(av[5])==0){puts("start");St Z=S;puts(show(Z).c_str());puts(show(T).c_str());}continue;}
  bool sh=false;for(int i=0;i<nWM;i++)if(!(WM[i]&~(T.R&N.R)))sh=true;if(!sh){F["other region"]++;continue;}add("4 closing");
  // men at hand (rough): own men that are not next to the other king; closing puts and path demand
  int put_[2]={0,0};int cn1[2]={pc(T.sl[0]&T.O),pc(T.sl[1]&T.O)};bool men=true;int inf[2]={pc(T.sl[0]&T.in),pc(T.sl[1]&T.in)};int qr[2],tt[2],need[4];for(int c=0;c<2;c++){int q=0,B[2]={0,0},q0=0,b0[2]={0,0};for(int z=0;z<64;z++)if(let[z]>=0&&(let[z]>>2)==c){int kk=let[z]&3;bool r0=!(fm>>z&1);bool nh=!(fm&KA[K[1-c]]&bb(z));if(kk==2){B[!(DARK>>z&1)]+=nh;b0[!(DARK>>z&1)]+=r0;}else q+=nh,q0+=r0;}if(q0<inf[c]+1||q0+min(b0[0],2)+min(b0[1],2)<cn1[c]+1)men=false;qr[c]=q;tt[c]=q+min(B[0],2)+min(B[1],2);}
  if(!men){F["men at hand for the closing"]++;continue;}add("5 men for closing");
  static map<Nd,array<int,5>> PM;auto it=PM.find(nd);if(it==PM.end()){array<int,5> r={0,0,0,0,0};r[0]=path(nd,cap,need);for(int i=0;i<4;i++)r[i+1]=need[i];if(PM.size()>200000)PM.clear();it=PM.emplace(nd,r).first;}if(it->second[0]!=1){F[it->second[0]?"path search stopped":"no path"]++;continue;}add("6 path");
  auto&r=it->second;for(int c=0;c<2;c++)if(qr[c]<r[3+c]+2||tt[c]<r[1+c]+2)men=false;if(!men){F["men for the path"]++;continue;}add("7 men for path");if(w5)add("8 same with 5 men windows only");}
 printf("k=%d total %.2e  (%.0f s)\n",k,tot,chrono::duration<double>(chrono::steady_clock::now()-t0).count());double base=C["0 class F"][0]+C["0 class F"][1]+C["0 class F"][2];for(auto&c:C){long s=c.second[0]+c.second[1]+c.second[2];printf("%-34s %.3g  (%.3f)  edge/one/both inside %ld %ld %ld\n",c.first.c_str(),tot*s/n,s/base,c.second[0],c.second[1],c.second[2]);}for(auto&f:F)printf("   lost: %-32s %.3f\n",f.first.c_str(),f.second/base);}
