// final set-up from the clean node (a1,a8,H): b1 N a2 R b2 B a7 R b7 B b8 N, rooks h1, h8, g1 and g8 empty; compared with the L3 region of finreg.log
#include "steps.hpp"
int main(){init();map<u64,pair<u64,vector<u64>>> C;{ifstream in("../v3/v3a/fin/finreg.log");string l;while(getline(in,l))if(l[0]=='C'){stringstream s(l.substr(2));u64 p,c,w;s>>p>>c;auto&e=C[p];e.first=c;while(s>>w)e.second.push_back(w);}}
 for(int H=8;H<16;H++){S s;if(!node(0,56,H,0,s)){puts("no node");continue;}vector<array<int,3>> want={{0,1,8},{0,8,2},{0,9,4},{1,48,2},{1,49,4},{1,57,8}};want.erase(remove_if(want.begin(),want.end(),[&](auto&w){return w[1]==H;}),want.end());
  bool done=false;vector<int> p(want.size());iota(p.begin(),p.end(),0);long tries=0;mt19937 rg(3);T best;for(int it=0;it<3000&&!done;it++){shuffle(p.begin(),p.end(),rg);T t;t.s=s;t.a.clr();bool g=true;tries++;for(int i:p)if(!exchP(t,want[i][0],want[i][1],want[i][2])){g=false;break;}if(!g)continue;
   // rooks: g1, h1, g8, h8 are given up
   if(!shrink(t.s,BB(6)|BB(7)|BB(62)|BB(63)))continue;if(!put(t,0,2,7)||!put(t,1,2,63))continue;done=true;best=t;}
  if(!done){printf("H %c2: FAIL\n",'a'+H-8);continue;}S&x=best.s;auto&e=C[BB(H)];u64 r=x.R&~(BB(6)|BB(62));vector<u64> c;comps(r,c);u64 R2=0;for(u64 y:c)if(pop(y)>pop(R2))R2=y;int sw=0;for(u64 w:e.second)if(!(w&~R2))sw++;
  printf("H %c2: ok after %ld orders, R %d, without g1 g8 %d, men %d, inside C1 (%d squares) %d, start windows in it %d of %zu, need w %d b %d, n8 %d %d n3 %d %d, squares used outside U %d\n",'a'+H-8,tries,pop(x.R),pop(R2),x.n(),pop(e.first),!(R2&~e.first),sw,e.second.size(),best.a.need[0][0][0],best.a.need[1][0][0],best.a.n8[0],best.a.n8[1],best.a.n3[0],best.a.n3[1],pop(x.U));}
}
