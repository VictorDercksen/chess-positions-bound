#include "dp.h"
int main(){for(int DK:{1,2,7}){DP dp(8,8,DK,8,15,40);auto t=chrono::steady_clock::now();dp.run(6,1,3,4,{1,.5,.5,.75},{1,.5,.5,.75});dp.run(2,3,5,5,{1,.5,.5,.75},{1,.5,.5,.75});
 printf("DK %d cells %d  %.2fs per pair, max states %d, sum states %lld, ops %.2e\n",DK,dp.ncell,chrono::duration<double>(chrono::steady_clock::now()-t).count()/2,dp.maxst,dp.stsum/2,dp.ops/2.);}}
