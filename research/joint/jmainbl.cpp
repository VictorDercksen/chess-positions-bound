// jmain MODE DK DBL CAP  oD gD hD  oM gM hM  TAG [first last]   MODE plain|ep|castle|castleep ; CAP 0 = K off
// plain, ep: unit = king square of M (64), kings of D on files 0..3 (left-right mirror gives the factor 2). castle: unit = rights.
#include "jblind.h"
#include "lump.h"
int main(int c,char**v){string mode=v[1];int DK=atoi(v[2]);bool dbl=atoi(v[3]);bool od=atoi(v[3])==2;int CAP=atoi(v[4]);string tag=v[11];
 PS ps(max(CAP,1),CAP>0);string cn=to_string(CAP);if(getenv("LUMP")){Lump L(ps,"val8_5.txt",atof(getenv("LUMP")));cn+=string("L")+getenv("LUMP");}for(auto&x:ps.st)for(auto&s:x)s.mm=s.sm;JDP dp(8,8,DK,dbl,ps);dp.wD={atof(v[5]),atof(v[6]),atof(v[7])};dp.wM={atof(v[8]),atof(v[9]),atof(v[10])};
 bool ep=mode=="ep"||mode=="castleep";dp.epmode=ep;dp.ck=getenv("CK")?atof(getenv("CK")):1;dp.freeM=getenv("FREEM")!=nullptr;dp.onlyDbl=od;dp.merge=getenv("MERGE")?atoi(getenv("MERGE")):0;auto t0=chrono::steady_clock::now();
 {string fn="out/p8_B"+cn+".txt";FILE*f=fopen(fn.c_str(),"w");for(auto&s:ps.st[8])fprintf(f,"%d %d %d %d %d\n",s.a,s.b,s.f,s.tm,s.mm);fclose(f);}
 auto fnm=[&](int u){return "out/"+tag+"."+to_string(u)+".bin";};
 auto put=[&](int u,JDP::Res&res,double nk){string fn=fnm(u);FILE*f=fopen((fn+".tmp").c_str(),"wb");for(auto&x:res)fwrite(&x[0],8,x.size(),f);fclose(f);rename((fn+".tmp").c_str(),fn.c_str());
  fprintf(stderr,"%s unit %d pairs %.0f rowops %.3e bops %.3e prog %lld bprog %lld slots %d bd %d t=%.1fs\n",tag.c_str(),u,nk,dp.rowops,dp.bops,dp.nprog,dp.nbprog,dp.maxslots,dp.maxbd,chrono::duration<double>(chrono::steady_clock::now()-t0).count());};
 if(mode=="plain"||mode=="ep"){int a=c>12?atoi(v[12]):0,b=c>13?atoi(v[13]):64;vector<pair<int,int>> kd;for(int f=0;f<4;f++)for(int r=0;r<8;r++)kd.push_back({f,r});
  for(int u=a;u<b;u++){if(ifstream(fnm(u)).good())continue;JDP::Res res;dp.runKm(u/8,u%8,kd,res);put(u,res,32);}}
 else for(int rm=0;rm<4;rm++)for(int rd=0;rd<4;rd++)if(rm||rd){int u=rm*4+rd;if(ifstream(fnm(u)).good())continue;dp.force.clear();if(rm&1)dp.force[56]=1;if(rm&2)dp.force[0]=1;if(rd&1)dp.force[63]=2;if(rd&2)dp.force[7]=2;JDP::Res res;double n=0;
   for(int a=0;a<64;a++){if((rm&&a!=32)||dp.force.count(a))continue;vector<pair<int,int>> kd;for(int b=0;b<64;b++)if((!rd||b==39)&&!dp.force.count(b))kd.push_back({b/8,b%8});dp.runKm(a/8,a%8,kd,res);n+=kd.size();}put(u,res,n);}
}
