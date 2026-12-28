#include "base.hpp"
// does c hold a valid pair and besides it a man that fits a cell of colour lam (0 dark 1 light)
static bool spare(const T8&c,int lam){for(int e=0;e<8;e++)if(c[e]){int k=e&3;if(k==1+(1-lam))continue;T8 d=c;d[e]--;if(valid(d))return true;}return false;}
int main(int ac,char**av){setup();Fam A(ND.size(),vector<char>(CL.size(),0));for(auto&f:A)for(int i:VL)f[i]=CL[i][3]<=NKN&&CL[i][7]<=NKN;Fam F=closure(A);stat("Fam",A,F);
 for(int lam=0;lam<2;lam++){Fam X=F;for(auto&f:X)for(int i:VL)if(!spare(CL[i],lam))f[i]=0;Fam G=closure(X);stat(lam?"keep a spare man for a light cell":"keep a spare man for a dark cell",X,G);}
 {Fam X=F;for(auto&f:X)for(int i:VL)if(!spare(CL[i],0)&&!spare(CL[i],1))f[i]=0;Fam G=closure(X);stat("keep any spare man",X,G);}}
