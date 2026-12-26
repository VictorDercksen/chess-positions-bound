#define main main_
#include "nodes.cpp"
#undef main
int main(int c,char**v){load("gc6b.txt");mt19937 rng(7);for(int s=0;s<64;s++){if(s%8<7)doms.push_back({s,s+1});if(s<56)doms.push_back({s,s+8});}int a=atoi(v[1]),a2=atoi(v[2]),b=atoi(v[3]);map<string,int> H;
 for(auto&t:randT(a,b,a2,b,atoi(v[4]),rng)){WNode P=wnode(a,b,t),Q=wnode(a2,b,t);if(!P.ok||!Q.ok){H["RL "+to_string(P.ok)+to_string(Q.ok)+" men "+to_string(28-pc(nbr(a)|nbr(b)|1ull<<a|1ull<<b)-2)]++;continue;}string s;
  if(!isSealed(a,a2)&&!exch2(a,b,a2,P.N,P.men,0,8))s+=" a2out";u64 both=nbr(a)&nbr(a2);for(int c=0;c<64;c++)if(both>>c&1&&!exch2(a,b,c,P.N,P.men,0,8,false,-1,(c%8==a%8||c/8==a/8)?4:2))s+=" common"+to_string(c);
  int lx=2*(a%8)-a2%8,ly=2*(a/8)-a2/8;int L=((lx|ly)&~7)?-1:ly*8+lx;if(!isSealed(a2,a)&&!exch2(a2,b,a,Q.N,Q.men,0,8,true,L))s+=" refill";u64 fp=P.N.C1|P.N.S,nw=(nbr(a2)|1ull<<a2)&~(nbr(a)|1ull<<a);for(int c=0;c<64;c++)if(nw>>c&1&&!(fp>>c&1)&&!(stuckKinds(P.N,c)&&stuckKinds(P.N,c)!=15&&harmless(stuckKinds(P.N,c),c%8==a2%8||c/8==a2/8)))s+=" new"+to_string(c);
  bool w=wstep(a,a2,b,t,P,Q);if(s==""&&!w)s=" window";if(w)s=" OK";H["stuck "+to_string(pc(P.stuck))+"/"+to_string(pc(Q.stuck))+s]++;}
 for(auto&h:H)printf("%s: %d\n",h.first.c_str(),h.second);}
