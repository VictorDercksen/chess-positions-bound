#define main main_
#include "nodes.cpp"
#undef main
int main(int c,char**v){load("gc6b.txt");mt19937 rng(7);for(int s=0;s<64;s++){if(s%8<7)doms.push_back({s,s+1});if(s<56)doms.push_back({s,s+8});}int a=atoi(v[1]),a2=atoi(v[2]),b=atoi(v[3]);map<string,int> H;
 for(auto&t:randT(a,b,a2,b,30,rng)){WNode P=wnode(a,b,t),Q=wnode(a2,b,t);if(!P.ok||!Q.ok){Node N=nodeEval(a2,b,tm_(t),2);string s="Pok "+to_string(P.ok)+" Qok "+to_string(Q.ok);for(auto&f:N.flag)s+=" "+to_string(f.first)+"/"+to_string(f.second);H[s]++;continue;}
  if(!isSealed(a,a2)&&!exch2(a,b,a2,P.N,P.men,0,8))H["a2 out"]++;u64 both=nbr(a)&nbr(a2);for(int c=0;c<64;c++)if(both>>c&1&&!exch2(a,b,c,P.N,P.men)){H["common "+to_string(c)]++;for(int kz=0;kz<4;kz++)for(int k=0;k<4;k++)if(!exch2(a,b,c,P.N,P.men,0,1<<k))H["  common "+to_string(c)+" y "+to_string(k)]++;}
  if(!isSealed(a2,a)&&!exch2(a2,b,a,Q.N,Q.men,0,8,true))H["refill"]++;if(!wstep(a,a2,b,t,P,Q))H["step"]++;}
 for(auto&h:H)printf("%s: %d\n",h.first.c_str(),h.second);}
