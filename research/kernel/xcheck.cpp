// recombine the exact bins of one weight point with one global letter table, compare with the floating point run
#include "count.hpp"
int main(int argc,char**argv){W w;w.AN=atoi(argv[2]);w.AD=atoi(argv[3]);w.GN=atoi(argv[4]);w.GD=atoi(argv[5]);Counter<Dbl> C(w,1,5);ifstream in(argv[1]);long k[10];string v;double s=0;while(true){bool ok=true;for(auto&x:k)if(!(in>>x))ok=false;if(!ok||!(in>>v))break;double d=strtod(v.c_str(),0);s+=d/pow(w.AD,k[0]+k[1])/pow(w.GD,k[2])*C.C[C.ci(k[6],k[7],k[8],k[9])].v/pow(w.AN,8)/pow(w.GN,8);}printf("%s: %.9e\n",argv[1],s);}
