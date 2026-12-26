// Upper bound for the number of ways to give kinds to the "other men".
// n men, of which o are first on a rank/file ray (not enemy Q,R), g first on a diagonal (not enemy Q,B), h a knight move away (not enemy N), f=n-o-g-h free.
// Enemy = side to move (attacker), own = side of the king that must be safe. excess enemy<=Ew, own<=Eb, sum<=Ew+Eb-j.
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u128;
struct Letters{ u128 C[33][33]; vector<array<u128,9>> beta; // beta[a][E]: own letters on a squares, excess exactly E
 vector<vector<array<u128,9>>> P; // QRN tables on demand
 int RW=2,RB=2; Letters(int RW_=2,int RB_=2):RW(RW_),RB(RB_){memset(C,0,sizeof C);for(int i=0;i<33;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<=i-1?C[i-1][j]:0);}
  beta.resize(32);for(int a=0;a<32;a++){beta[a].fill(0);for(int b=0;b<=a;b++){u128 mono=b>=2?C[a/2][b]+C[a-a/2][b]:0,tot=C[a][b]-mono;int r=a-b;for(int q=0;q<=r;q++)for(int k=0;k<=r-q;k++){int nn=r-q-k;u128 w=C[r][q]*C[r-q][k];int e=max(q-1,0)+max(k-RB,0)+max(nn-2,0);int e1=e+max(b-2,0),e2=e+b-1;if(e1<9)beta[a][e1]+=w*tot;if(mono&&e2<9)beta[a][e2]+=w*mono;}}}}
 // enemy Q,R,N on f free, o, g, h squares: tab[k][e]
 typedef array<array<u128,9>,16> Tab; map<array<int,4>,Tab> memo;
 const Tab&qrn(int f,int o,int g,int h){auto it=memo.find({f,o,g,h});if(it!=memo.end())return it->second;Tab&t=memo[{f,o,g,h}];for(auto&x:t)x.fill(0);
  for(int qf=0;qf<=min(f,9);qf++)for(int qh=0;qh<=min(h,9-qf);qh++){u128 w1=C[f][qf]*C[h][qh];int e1=max(qf+qh-1,0);for(int rf=0;rf<=min(f-qf,10);rf++)for(int rg=0;rg<=min(g,10-rf);rg++)for(int rh=0;rh<=min(h-qh,10-rf-rg);rh++){int e2=e1+max(rf+rg+rh-RW,0);if(e2>8)break;u128 w2=w1*C[f-qf][rf]*C[g][rg]*C[h-qh][rh];int av=f-qf-rf+o+g-rg;for(int nn=0;nn<=min(av,10);nn++){int e=e2+max(nn-2,0),k=qf+qh+rf+rg+rh+nn;if(e>8||k>15)break;t[k][e]+=w2*C[av][nn];}}}
  return t;}
 // enemy total by split (fs of f, os of o on the king's colour); result[k][e]
 void enemy(int f,int o,int g,int h,vector<Tab>&out){ out.assign((f+1)*(o+1),Tab());for(auto&t:out)for(auto&x:t)x.fill(0);
  for(int bf=0;bf<=min(f,10);bf++)for(int bo=0;bo<=min(o,10-bf);bo++)for(int bh=0;bh<=min(h,10-bf-bo);bh++){int b=bf+bo+bh;const Tab&q=qrn(f-bf,o-bo,g,h-bh);u128 all=C[f][bf]*C[o][bo]*C[h][bh];
   for(int fs=0;fs<=f;fs++)for(int os=0;os<=o;os++){u128 mono=0;if(b>=2){if(!bh)mono+=C[fs][bf]*C[os][bo];mono+=C[f-fs][bf]*C[o-os][bo]*C[h][bh];}Tab&t=out[fs*(o+1)+os];
    for(int k=0;k+b<=15;k++)for(int e=0;e<9;e++)if(q[k][e]){int e1=e+max(b-2,0),e2=e+b-1;if(e1<9)t[k+b][e1]+=q[k][e]*(all-mono);if(mono&&e2<9)t[k+b][e2]+=q[k][e]*mono;}}}
 }
};
