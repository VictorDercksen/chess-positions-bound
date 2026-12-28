// uncompressed pass split by the type of D's king square, with weights by type: jm5 DK out  -> P[tm][td][state][n]
#include "jb2.h"
#include "lump.h"
static int typ(int s){int f=s/8,r=s%8;f=min(f,7-f);r=min(r,7-r);if(f>r)swap(f,r);if(f==0)return r==0?0:r==1?1:2;if(f==1)return r==1?3:4;return 5;}
int main(int c,char**v){setenv("BLIND","1",1);int DK=atoi(v[1]);double WD[6][2]={{.92,.96},{.905,.945},{.89,.945},{.875,.93},{.86,.923},{.86,.93}};if(getenv("ONEW"))for(auto&x:WD)x[0]=.875,x[1]=.9375;if(getenv("WD6")){stringstream z(getenv("WD6"));for(auto&x:WD)z>>x[0]>>x[1];}PS ps(5,true);Lump L(ps,"val8_5.txt",.00002,false);for(auto&x:ps.st)for(auto&s:x)s.mm=s.sm;{FILE*f=fopen("/dev/null","w");for(auto&s:ps.st[8])fprintf(f,"%d %d %d %d\n",s.a,s.b,s.f,s.tm);fclose(f);}
 size_t R=ps.st[8].size()*32;vector<double> P(36*R,0.);JDP dp(8,8,DK,false,ps);dp.ck=1;dp.wD={.75,.75,.875};auto t0=chrono::steady_clock::now();for(int u=0;u<64;u++){for(int td=0;td<6;td++){vector<pair<int,int>> kd;for(int k=0;k<32;k++)if(typ(k)==td)kd.push_back({k/8,k%8});dp.wM={WD[td][0],WD[td][0],WD[td][1]};JDP::Res res;dp.runKm(u/8,u%8,kd,res);double*q=&P[(typ(u)*6+td)*R];for(auto&x:res)for(size_t i=0;i<x.size();i++)q[i]+=x[i];}if(u%8==7)fprintf(stderr,"%d t %.0f\n",u,chrono::duration<double>(chrono::steady_clock::now()-t0).count());}
 FILE*f=fopen(v[2],"wb");fwrite(&P[0],8,P.size(),f);fclose(f);}
