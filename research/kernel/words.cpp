#include "kauto.hpp"
int main(){KAuto K(1,5,true); map<array<int,4>,int>g;for(int w=1;w<128;w++){string s=Local::toS(w);int p=0,b=0,f=0,u=0;for(char c:s)if(c=='W')p++,u++;else{b++;if(u)u--,f++;}g[{K.cls[w],p,b,f}]++;}
 printf("word groups %zu\n",g.size()); // reachable pawn states
 set<array<int,4>>cur{{K.mid[0][0],0,0,0}};vector<vector<array<int,2>>>dummy;
 for(int d=0;d<8;d++){ // representative raw state for each minimised id
  vector<int>rp(K.msize[d],-1);for(size_t s=0;s<K.S[d].size();s++)if(K.mid[d][s]>=0)rp[K.mid[d][s]]=s; set<array<int,4>>nx;for(auto&s:cur)for(auto&[k,c]:g){int t=K.D[d][rp[s[0]]][k[0]];if(t<0||K.mid[d+1][t]<0)continue;array<int,4>u{K.mid[d+1][t],s[1]+k[1],s[2]+k[2],s[3]+k[3]};if(u[1]>8||u[2]>8)continue;nx.insert(u);}
  cur=nx;printf("depth %d pawn states %zu\n",d+1,cur.size());}
 for(size_t i=0;i<K.rep.size();i++){printf("class %zu:",i);for(int w=1;w<128;w++)if(K.cls[w]==(int)i&&w<32)printf(" %s",w==1?"-":Local::toS(w).c_str());puts("");}}
