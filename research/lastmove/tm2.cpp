#include "dp2.h"
int main(){for(int q:{10,70,71}){int DK=q/10;DP dp(8,8,DK,q%10,8,15,40,18);auto t=chrono::steady_clock::now();dp.run(6,1,3,4,{1,.5,.5,.75},{1,.5,.5,.75});dp.run(2,3,5,5,{1,.5,.5,.75},{1,.5,.5,.75});
 printf("DKdbl %d cells %d  %.2fs per pair, max states %d, sum states %lld, ops %.2e\n",q,dp.ncell,chrono::duration<double>(chrono::steady_clock::now()-t).count()/2,dp.maxst,dp.stsum/2,dp.ops/2.);}}
