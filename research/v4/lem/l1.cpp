#include "base.hpp"
int main(int ac,char**av){setup();for(auto&x:ND){string f="t/S6_"+to_string(x.cw)+"_"+to_string(x.cb)+"_0";if(!ifstream(f).good()){printf("missing %s\n",f.c_str());return 1;}}
 Fam A(ND.size(),vector<char>(CL.size(),0));for(auto&f:A)for(int i:VL)f[i]=CL[i][3]<=NKN&&CL[i][7]<=NKN;int r;Fam F=closure(A,&r);printf("rounds %d\n",r);stat("Fam",A,F);
 for(int x:{0,1,3}){Fam X=F;for(auto&f:X)for(int i:VL)if(!CL[i][x])f[i]=0;Fam G=closure(X);stat((string("keep ")+NM[x]).c_str(),X,G);
  Fam Y=G;for(auto&f:Y)for(int i:VL)if(f[i]){T8 c=CL[i];c[x]--;if(!valid(c))f[i]=0;}Fam H=closure(Y);stat((string("keep ")+NM[x]+" and a pair besides").c_str(),Y,H);}}
