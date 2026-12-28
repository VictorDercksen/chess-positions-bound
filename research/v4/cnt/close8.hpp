// closing test for a skeleton: first men F (neutral, never moved: they may be pawns), seen empty squares S, blocked squares BL, at most t men on the start region
#pragma once
#include "eng8.hpp"
struct Pl{int mD[2],mL[2],bD[2],bL[2];bool ok;u64 R0,Q,Rend;int m[2][6];int puts;long noroom;};// m[c][j]: puts of colour c, class index 0: any (15), 1: QRN, 2: N, 3: QR, 4: R, 5: B
static const int KMI[6]={15,11,8,3,4,2};
static bool startst(St&S,int a,int b,u64 F,u64 seen,u64 BL,int k,int t){memset(&S,0,sizeof S);S.K[0]=a;S.K[1]=b;T0=26-k;S.BL=BL;S.O=~(S.kk()|seen);S.mb=S.O&~F;FOR(z,S.O){S.id[z]=255;for(int i=0;i<2;i++)if(KNA[S.K[i]]>>z&1)S.id[z]&=~cls(1-i,8);}
 for(int i=0;i<2;i++)for(int e=0;e<8;e++)for(int j=0;j<RL[S.K[i]][e];j++){int z=RY[S.K[i]][e][j];if(S.kk()>>z&1)break;if(F>>z&1){S.id[z]&=~ATT(i,e<4);break;}}
 S.kp=F;S.nR=0;if(!regrow(S))return false;S.nR=min(t,pc(S.R));S.ct=0;return safe(S);}
// squares whose men are at hand: region of the start and squares emptied since then
static bool closeN(St&S,Pl&p,u64 all0){ for(int i=0;i<6;i++)p.m[0][i]=p.m[1][i]=0;for(int c=0;c<2;c++)p.mD[c]=p.mL[c]=p.bD[c]=p.bL[c]=0;p.puts=0;p.Q=~0ull; if(!settle(S))return false; for(int it=0;it<12;it++){ u64 e[2];bool done=true;for(int i=0;i<2;i++){e[i]=KA[S.K[i]]&~S.kk()&~S.cert()&~CORN;if(e[i])done=false;} if(done)return true;
   int bs=-9999,bi=0,bj=0,bz=0;St B;u64 bq=0;for(int i=0;i<2;i++)FOR(z,e[i])for(int j=0;j<6;j++){St T=S;long nr=NOROOM;u64 q=0;if(S.R>>z&1){}Vis v0;(void)v0;RFQ=0;if(!put(T,z,i,KMI[j]))continue;q=NOROOM>nr?RFQ:all0&~S.O;int sc=2*ucells(T,T.R)-pc(T.O)+(j==0?3:j==1?1:-4*j)-(NOROOM>nr?0:0);if(sc>bs)bs=sc,bi=i,bj=j,bz=z,B=T,bq=q;break;}
   if(bs==-9999)return false; S=B;p.m[bi][bj]++;if(bj==0)(DARK>>bz&1?p.mD:p.mL)[bi]++;if(bj==4)(DARK>>bz&1?p.bD:p.bL)[bi]++;p.puts++;p.Q&=bq; } return false;}
static Pl closeTest(int a,int b,u64 F,u64 seen,u64 BL,int k,int t){Pl p;p.ok=false;St S;if(!startst(S,a,b,F,seen,BL,k,t))return p;p.R0=S.R;BUDGET=20000;long n0=NOROOM;if(!closeN(S,p,~(S.kk()|seen|F|BL)))return p;p.noroom=NOROOM-n0;p.Rend=S.R;p.Q&=p.R0|~0ull;p.ok=true;return p;}
