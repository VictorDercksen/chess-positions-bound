#include "count.hpp"
#ifdef EXACT
typedef U256 T;
#else
typedef Dbl T;
#endif
int main(int argc,char**argv){int F=atoi(argv[1]),CAP=atoi(argv[2]);bool useK=atoi(argv[3]);W w;if(argc>5){w.AN=atoi(argv[4]);w.AD=atoi(argv[5]);w.GN=atoi(argv[6]);w.GD=atoi(argv[7]);} auto t0=clock();
 Counter<T> C(w,F,CAP);C.useK=useK;fprintf(stderr,"table %.1fs; pawn states",(clock()-t0)/1e6);for(auto&p:C.ps)fprintf(stderr," %zu",p.size());fprintf(stderr,"\n");
 T tot(0);double dt=0;for(int ky=0;ky<8;ky++)for(int kx=0;kx<4;kx++){int R,H;T s=C.run(kx,ky,R,H); // divide exactly, rounding up
   s=s.divc(ipow(w.AD,R)).divc(ipow(w.GD,H)).divc(ipow(w.AN,8)).divc(ipow(w.GN,8)); tot+=s*4; dt+=s.d()*4; fprintf(stderr,"k(%d,%d) %.6e  t=%.0f\n",kx,ky,s.d(),(clock()-t0)/1e6);}
 printf("plain positions, both sides to move: %s (%.6e)\n",tot.str().c_str(),dt);}
