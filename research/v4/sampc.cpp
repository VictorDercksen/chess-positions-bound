// positions in check: exactly one checking man m (side to move in check), the other king not attacked; m can be taken back by a quiet move to a square from which no king is attacked so that the position before is in the class.
// also: membership as a function.  usage: sampc k draws seed cap
#define main main0
#include "samp5.cpp"
#undef main
static map<Nd,array<int,5>> PM;
static int member(const int*K,const u64*P,int k,int cap){ // 0 member, else number of the first failing condition
  St S;memset(&S,0,sizeof S);S.gh[0]=S.gh[1]=-1;S.K[0]=K[0];S.K[1]=K[1];S.P[0]=P[0];S.P[1]=P[1];T0=26-k;u64 pw=P[0]|P[1];u64 fm=0,seen=0;for(int i=0;i<2;i++){FOR(z,KNA[K[i]])if(let[z]==(1-i)*4+3)return 9;for(int e=0;e<8;e++)for(int j=0;j<RL[K[i]][e];j++){int z=RY[K[i]][e][j];if(z==K[1-i]||(pw>>z&1))break;if(let[z]>=0){int q=let[z]&3;if((let[z]>>2)!=i&&(q==0||(e<4?q==1:q==2)))return 9;fm|=bb(z);break;}seen|=bb(z);}}
  Nd nd{K[0],K[1],P[0],P[1]};St N;if(!nodeS(nd,N))return 1;u64 all=~(S.kk()|S.pw()|seen);S.O=all;S.mb=all&~fm;FOR(z,all){S.id[z]=255;for(int i=0;i<2;i++)if(KNA[K[i]]>>z&1)S.id[z]&=~cls(1-i,8);}
  for(int i=0;i<2;i++)for(int e=0;e<8;e++)for(int j=0;j<RL[K[i]][e];j++){int z=RY[K[i]][e][j];if((S.kk()|S.pw())>>z&1)break;if(fm>>z&1){S.id[z]&=~ATT(i,e<4);break;}}
  S.nR=0;if(!regrow(S))return 2;u64 R0=S.R;int nr=0;FOR(z,R0)nr+=let[z]>=0;S.nR=nr;S.ct=0;bool w6=false;for(int i=0;i<nWM&&!w6;i++)if(!(WM[i]&~R0))w6=winok(WM[i],WM[i]&(KNA[K[0]]|KNA[K[1]])?5:6);if(!w6)return 3;
  St T;bool cg=false;for(int tr=0;tr<3&&!cg;tr++){T=S;FREE_=tr==0?3:tr==1?0:6;BUDGET=20000;cg=tidy(T);}FREE_=3;if(!cg)return 4;bool sh=false;for(int i=0;i<nWM;i++)if(!(WM[i]&~(T.R&N.R)))sh=true;if(!sh)return 4;
  bool men=true;int qr[2],tt[2],need[4];for(int c=0;c<2;c++){int cn=pc(T.sl[c]&T.O),in=pc(T.sl[c]&T.in);int q=0,B[2]={0,0},q0=0,b0[2]={0,0};for(int z=0;z<64;z++)if(let[z]>=0&&(let[z]>>2)==c){int kk=let[z]&3;bool r0=!(fm>>z&1);bool nh=!(fm&KA[K[1-c]]&bb(z));if(kk==2){B[!(DARK>>z&1)]+=nh;b0[!(DARK>>z&1)]+=r0;}else q+=nh,q0+=r0;}if(q0<in+1||q0+min(b0[0],2)+min(b0[1],2)<cn+1)men=false;qr[c]=q;tt[c]=q+min(B[0],2)+min(B[1],2);}if(!men)return 5;
  auto it=PM.find(nd);if(it==PM.end()){array<int,5> r={0,0,0,0,0};r[0]=path(nd,cap,need);for(int i=0;i<4;i++)r[i+1]=need[i];it=PM.emplace(nd,r).first;}auto&r=it->second;if(r[0]!=1)return 6;for(int c=0;c<2;c++)if(qr[c]<r[3+c]+2||tt[c]<r[1+c]+2)return 7;return 0;}
int main(int ac,char**av){ini();rdg();int k=atoi(av[1]);long n=atol(av[2]);g.seed(atoi(av[3])*100+k);int cap=atoi(av[4]);double ck[5]={1,4,6,4,1};double tot=64.*63*ck[k]*pow(24,k)*2*exp(lgamma(63-k)-lgamma(27-k)-lgamma(37))*pow(8,26-k);long c1=0,c2=0,q=0,qm=0,rt=0;
 for(long t=0;t<n;t++){int K[2]={(int)(g()&63),0};do K[1]=g()&63;while(K[1]==K[0]);u64 P[2]={0,0};int pp[4]={0,1,2,3};shuffle(pp,pp+4,g);for(int i=0;i<k;i++)P[g()&1]|=bb((1+g()%6)*8+pp[i]*2+(g()&1));u64 pw=P[0]|P[1];if(pw>>K[0]&1||pw>>K[1]&1||dist(K[0],K[1])<2)continue;u64 occ=pw|bb(K[0])|bb(K[1]);int sqs[62],m=0;for(int s=0;s<64;s++)if(!(occ>>s&1))sqs[m++]=s;
  memset(let,-1,sizeof let);int ct[2][5]={{0}};for(int e=0;e<26-k;e++){int j=e+g()%(m-e);swap(sqs[e],sqs[j]);int v=g()&7;let[sqs[e]]=v;ct[v>>2][(v&3)==2?(DARK>>sqs[e]&1?2:4):v&3]++;}
  bool ok=true;for(int i=0;i<2;i++)ok&=ct[i][0]>=1&&ct[i][1]>=2&&ct[i][3]>=2&&ct[i][2]>=1&&ct[i][4]>=1;ok&=ct[0][2]+ct[1][2]<=4&&ct[0][4]+ct[1][4]<=4;int nw=1+pc(P[0]);for(int j=0;j<5;j++)nw+=ct[0][j];if(!ok||nw<12||nw>16)continue;{St Z;memset(&Z,0,sizeof Z);Z.K[0]=K[0];Z.K[1]=K[1];Z.P[0]=P[0];Z.P[1]=P[1];if(!pawnok(Z))continue;}
  // checkers
  int at[2]={0,0},chk=-1;for(int i=0;i<2;i++){FOR(z,KNA[K[i]])if(let[z]==(1-i)*4+3)at[i]++,chk=z;for(int e=0;e<8;e++)for(int j=0;j<RL[K[i]][e];j++){int z=RY[K[i]][e][j];if(z==K[1-i]||(pw>>z&1))break;if(let[z]>=0){int q=let[z]&3;if((let[z]>>2)!=i&&(q==0||(e<4?q==1:q==2)))at[i]++,chk=z;break;}}}
  if(at[0]+at[1]==0){q++;qm+=member(K,P,k,cap)==0;continue;}if(at[0]+at[1]!=1)continue;c1++;int kind=let[chk];u64 oc=occ;for(int z=0;z<64;z++)if(let[z]>=0)oc|=bb(z);bool any=false;u64 mv=slide(kind&3,chk,~oc)&~oc;FOR(t2,mv)if(!any){let[chk]=-1;let[t2]=kind;int r=member(K,P,k,cap);if(r==0)any=true;if(r!=9)rt++;let[t2]=-1;let[chk]=kind;}c2+=any;}
 printf("k=%d quiet %.3g (%ld), members %.3g; one checking man, one side to move %.3g (%ld), taken back into the class %.3g (%ld)\n",k,tot*q/n,q,tot*qm/n,tot/2*c1/n,c1,tot/2*c2/n,c2);}
