// compare own stage 1 with the author's goodS on skeletons of random positions
#include "my.hpp"
namespace au{
#undef B1
#include "../v2/goods.hpp"
}
#define B1(s) (1ull<<(s))
int main(int c,char**v){init();au::ini();mt19937_64 g(atoi(v[1]));int per=atoi(v[2]);ifstream f("../v2/pairs18.txt");int a,b;long tot=0,dif=0,difR=0,difhm=0,gave=0,okk=0,nog=0;map<string,long> H;while(f>>a>>b){int K[2]={a,b};long n=0,oks=0;set<string> seen;while(n<per){u64 occ=0;while(pop(occ)<26){int s=g()&63;if(s!=a&&s!=b)occ|=B1(s);}u64 G=0;u8 nb[64]={};for(int i=0;i<2;i++)for(int d=0;d<8;d++)for(int j=0;j<RN[K[i]][d];j++){int q=RY[K[i]][d][j];if(q==K[1-i])break;if(occ>>q&1){G|=B1(q);nb[q]|=1<<i;break;}}
   n++;tot++;Res r=stage1(a,b,G,nb);au::GS s=au::goodS(a,b,G,nb);if(!r.code)oks++,okk++;if((r.code==0)!=s.ok){dif++;H[to_string(r.code)+" / "+(s.ok?"ok":s.why.substr(0,5))]++;}else if(s.ok){if(r.Z!=s.Z||r.R!=s.R||r.m[0]!=s.m[0]||r.m[1]!=s.m[1])difR++;if(r.h[0]!=s.h[0]||r.h[1]!=s.h[1]||r.o[0]!=s.o[0]||r.o[1]!=s.o[1])difhm++;if(r.gave){gave++;Res q=stage1(a,b,G,nb,false);if(q.code)nog++;}}}
  printf("%s%s ok %.4f | so far: skeletons %ld verdict differs %ld, Z/R/m differ %ld, h/o differ %ld; with a given up square %ld, needed %ld\n",sq(a).c_str(),sq(b).c_str(),(double)oks/n,tot,dif,difR,difhm,gave,nog);fflush(stdout);}for(auto&h:H)printf("  own code / author: %s %ld\n",h.first.c_str(),h.second);}
