// main3 MODE DK DBL  oD gD hD  oM gM hM  TAG     (colour tilt 1). MODE plain | ep | castle
// writes out/TAG.<unit>.bin : NFIN x ncell doubles, sum over the king pairs of the unit. Existing units are skipped (restart).
// plain, ep: unit = king square of M with file 0..3, all king squares of D (left-right mirror gives the factor 2).
// castle: unit = (rights of M)*4+(rights of D), 1 = kingside, 2 = queenside; the corner rooks are forced squares.
#include "dp3.h"
int main(int c,char**v){string mode=v[1];int DK=atoi(v[2]);bool dbl=atoi(v[3]);Wt D{1,atof(v[4]),atof(v[5]),atof(v[6])},M{1,atof(v[7]),atof(v[8]),atof(v[9])};string tag=v[10];
 DP dp(8,8,DK,dbl,8,15,40);dp.epmode=mode=="ep"||mode=="castleep";auto t0=chrono::steady_clock::now();
 auto go=[&](int unit,vector<array<int,4>> pairs){string fn="out/"+tag+"."+to_string(unit)+".bin";if(ifstream(fn).good())return;vector<vector<double>> S(NFIN,vector<double>(dp.ncell,0.));dp.ops=0;
  for(auto&q:pairs){auto r=dp.run(q[0],q[1],q[2],q[3],D,M);for(int s=0;s<NFIN;s++)for(int i=0;i<dp.ncell;i++)S[s][i]+=r[s][i];}
  FILE*f=fopen((fn+".tmp").c_str(),"wb");for(auto&x:S)fwrite(&x[0],8,x.size(),f);fclose(f);rename((fn+".tmp").c_str(),fn.c_str());
  fprintf(stderr,"%s unit %d pairs %zu ops %.3e maxstates %d t=%.0fs\n",tag.c_str(),unit,pairs.size(),dp.ops,dp.maxst,chrono::duration<double>(chrono::steady_clock::now()-t0).count());};
 if(mode=="plain"||mode=="ep"){for(int kf=0;kf<4;kf++)for(int kr=0;kr<8;kr++){vector<array<int,4>> P;for(int a=0;a<8;a++)for(int b=0;b<8;b++)if(max(abs(a-kf),abs(b-kr))>1)P.push_back({kf,kr,a,b});go(kf*8+kr,P);}}
 else for(int rm=0;rm<4;rm++)for(int rd=0;rd<4;rd++)if(rm||rd){dp.force.clear();if(rm&1)dp.force[56]=1;if(rm&2)dp.force[0]=1;if(rd&1)dp.force[63]=2;if(rd&2)dp.force[7]=2;vector<array<int,4>> P;
   for(int a=0;a<64;a++)for(int b=0;b<64;b++){if(rm&&a!=32)continue;if(rd&&b!=39)continue;if(dp.force.count(a)||dp.force.count(b))continue;if(max(abs(a/8-b/8),abs(a%8-b%8))<=1)continue;P.push_back({a/8,a%8,b/8,b%8});}go(rm*4+rd,P);}
 // table of cells
 FILE*f=fopen("out/cells.txt","w");for(auto&B:dp.bl)for(int m=0;m<=B.mm;m++)for(int d=0;d<=B.dm;d++)fprintf(f,"%d %d %d %d %d %d\n",B.a,B.b,B.f,m,d,(int)dp.valid(B.a,B.b,B.f,m,d));fclose(f);}
