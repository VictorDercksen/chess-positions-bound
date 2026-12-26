// exact bins. usage: bins MODE AN AD GN GD F CAP OUT ; MODE plain|plain0|extra . One weight point per run.
// line: class(Ro Rg H) RW RB nforced n Ew Eb j value scale: value/(AD^R GD^H) = weighted number of shapes
#include "count.hpp"
int main(int argc,char**argv){string mode=argv[1];W w;w.AN=atoi(argv[2]);w.AD=atoi(argv[3]);w.GN=atoi(argv[4]);w.GD=atoi(argv[5]);int F=atoi(argv[6]),CAP=atoi(argv[7]);auto t0=clock();
 Counter<U256> C(w,F,CAP,mode!="plain",false); map<array<int,6>,vector<U256>> acc; auto on=[](int a,int b){return a>=0&&a<8&&b>=0&&b<8;};long runs=0;
 auto job=[&](int kx,int ky,int RW,int RB,int nf,int mult){ if(C.force[kx][ky]>=0)return; runs++; int Ro=0,Rg=0,R,H;for(int dx=-1;dx<2;dx++)for(int dy=-1;dy<2;dy++)if((dx||dy)&&on(kx+dx,ky+dy))(dx&&dy?Rg:Ro)++; C.nforced=nf;C.bins.assign(31*729,U256(0));C.run(kx,ky,R,H);auto&v=acc[{Ro,Rg,H,RW,RB,nf}];if(v.empty())v.assign(31*729,U256(0));for(size_t i=0;i<v.size();i++)if(!C.bins[i].zero())v[i]+=C.bins[i]*mult;};
 auto clear=[&](){memset(C.force,-1,sizeof C.force);};
 if(mode!="extra"){for(int ky=0;ky<8;ky++)for(int kx=0;kx<4;kx++)job(kx,ky,2,2,0,4);} // x2 mirror x2 side to move
 else { // castling rights sets (white to move, black king safe), then x2 for the side to move; ep options 0 = none, else (file,side)
  // castling without ep: exact forced squares
  for(int s=1;s<16;s++){clear();int a=0,b=0;if(s&3)C.force[4][0]=2;if(s&1){C.force[7][0]=6;a++;}if(s&2){C.force[0][0]=6;a++;}if(s&4){C.force[7][7]=5;b++;}if(s&8){C.force[0][7]=5;b++;}
   if(s&12)job(4,7,2-a,2-b,a+b,2);else for(int ky=0;ky<8;ky++)for(int kx=0;kx<8;kx++)job(kx,ky,2-a,2-b,a+b,2);}
  fprintf(stderr,"castling runs %ld t=%.0f\n",runs,(clock()-t0)/1e6);
  // ep target on file ex, capturing pawn beside it on side es. Rights sets: none; white only (3 sets, needs white king e1);
  // black only (3 sets, black king e8); both (9 sets). With rights the rook squares are not required (upper bound).
  for(int ex=0;ex<8;ex++)for(int es=-1;es<2;es+=2){if(!on(ex+es,0))continue;for(int s=0;s<4;s++){if(!s&&ex>=4)continue;clear();C.force[ex][4]=4;C.force[ex][5]=C.force[ex][6]=0;C.force[ex+es][4]=3;if(s&1)C.force[4][0]=2;
    int mult=s==0?4:s==3?18:6; if(s&2)job(4,7,2,2,0,mult);else for(int ky=0;ky<8;ky++)for(int kx=0;kx<8;kx++)job(kx,ky,2,2,0,mult);}
   fprintf(stderr,"ep %d %d runs %ld t=%.0f\n",ex,es,runs,(clock()-t0)/1e6);} }
 ofstream o(argv[8]);for(auto&[k,v]:acc)for(int i=0;i<31*729;i++)if(!v[i].zero()){for(int x:k)o<<x<<' ';o<<i/729<<' '<<i/81%9<<' '<<i/9%9<<' '<<i%9<<' '<<v[i].str()<<'\n';}
 fprintf(stderr,"%s done runs %ld, %.0fs\n",mode.c_str(),runs,(clock()-t0)/1e6);}
