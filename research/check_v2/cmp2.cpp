// own membership test against the author's member0 (which has no test "good"), on random placements of the 18 classes
#include "memb.hpp"
namespace au{
#undef B1
#include "samp2_nomain.hpp"
}
#define B1(s) (1ull<<(s))
int main(int c,char**v){init();loadBad();au::ini();mt19937_64 g(atoi(v[1]));int per=atoi(v[2]);ifstream f("../v2/pairs18.txt");int a,b;long dif=0,n=0;map<string,long> H;map<int,long> alt;while(f>>a>>b){int m=0;while(m<per){int B[64];fill(B,B+64,-1);int cn[8]={};int ty[26];for(int&t:ty)t=g()&7,cn[t]++;int w=cn[0]+cn[1]+cn[2]+cn[3];if(w<10||w>16||cn[2]+cn[6]>9)continue;bool near=cn[0]&&cn[4]&&cn[1]>1&&cn[5]>1&&cn[3]>1&&cn[7]>1&&cn[2]>1&&cn[6]>1;if(!near)continue;for(int t:ty){int s;do s=g()&63;while(s==a||s==b||B[s]>=0);B[s]=t;}
   int r=memb(B,a,b);if(r==1&&(g()&15))continue;m++;n++;int q=au::member0(B,a,b);bool same=(r==0||r==7)==(q==0);if(!same)dif++;H[to_string(r)+"/"+to_string(q)]++;if(r==0||r>=5&&r<=7){ALTW=1;alt[(r==0)*2+(memb(B,a,b)==0)]++;ALTW=0;}}}
 printf("positions %ld, verdict differs %ld\n",n,dif);for(auto&h:H)printf("  own/author %s: %ld\n",h.first.c_str(),h.second);printf("member with first window pair only %ld, with another pair only %ld, both %ld\n",alt[2],alt[1],alt[3]);}
