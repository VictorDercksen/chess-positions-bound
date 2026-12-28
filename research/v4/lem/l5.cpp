#include "base.hpp"
// can the window keep a spare bishop of colour lam (either side) besides a valid pair
int main(){setup();Fam A(ND.size(),vector<char>(CL.size(),0));for(auto&f:A)for(int i:VL)f[i]=1;Fam F=closure(A);
 for(int both=0;both<2;both++){Fam X=F;for(auto&f:X)for(int i:VL)if(f[i]){bool g=false;for(int e:{1,5})if(CL[i][e]){T8 d=CL[i];d[e]--;if(valid(d))g=true;}if(!g)f[i]=0;}
 if(both){for(auto&f:X)for(int i:VL)if(f[i]&&CL[i][1]+CL[i][5]>2)f[i]=0;}
 Fam G=closure(X);stat(both?"spare dark bishop, at most 2 dark bishops":"spare dark bishop",X,G);}
 Fam X=F;for(auto&f:X)for(int i:VL)if(f[i]&&(CL[i][1]+CL[i][5]>2||CL[i][2]+CL[i][6]>2))f[i]=0;Fam G=closure(X);stat("at most 2 bishops of each colour",X,G);}
