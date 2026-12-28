// all skeletons (first men on the lines of both kings), own recursion over occupied/empty; own stage 1 against the author's goodS. args: class index
#include "my.hpp"
namespace au{
#undef B1
#include "../v2/goods.hpp"
}
#define B1(s) (1ull<<(s))
static long nS,nOK,dif,difn;static long double wt,wa;static long double Cb[63][27];static vector<int> sq_;static int K[2];
struct L{int i,d;};static vector<L> ls;
static void rec(size_t l,int j,u64 occ,u64 emp,u8*nb){if(l==ls.size()){int g=pop(occ);if(g>26)return;nS++;long double w=Cb[62-g-pop(emp)][26-g];wa+=w;Res r=stage1(K[0],K[1],occ,nb);au::GS s=au::goodS(K[0],K[1],occ,nb);if((r.code==0)!=s.ok)dif++;else if(s.ok&&(r.Z!=s.Z||r.R!=s.R||memcmp(r.m,s.m,8)||memcmp(r.h,s.h,8)||memcmp(r.o,s.o,8)))difn++;if(!r.code){nOK++;wt+=w;}return;}
 int k=K[ls[l].i],d=ls[l].d;if(j==RN[k][d]||RY[k][d][j]==K[1-ls[l].i]){rec(l+1,0,occ,emp,nb);return;}int q=RY[k][d][j];
 if(!(emp>>q&1)){u8 o=nb[q];nb[q]|=1<<ls[l].i;rec(l+1,0,occ|B1(q),emp,nb);nb[q]=o;}if(!(occ>>q&1))rec(l,j+1,occ,emp|B1(q),nb);}
int main(int c,char**v){init();au::ini();for(int n=0;n<=62;n++)for(int k=0;k<=26;k++)Cb[n][k]=k==0?1:n==0?0:Cb[n-1][k-1]+Cb[n-1][k];ifstream f("../v2/pairs18.txt");int a,b,i=0;while(f>>a>>b)if(i++==atoi(v[1])){K[0]=a;K[1]=b;}for(int x=0;x<2;x++)for(int d=0;d<8;d++)if(RN[K[x]][d])ls.push_back({x,d});u8 nb[64]={};rec(0,0,0,0,nb);
 printf("%s%s skeletons %ld verified %ld; verdict differs %ld, data differ %ld; share of occupied sets verified %.6Lf (all skeletons %.6Lf)\n",sq(K[0]).c_str(),sq(K[1]).c_str(),nS,nOK,dif,difn,wt/Cb[62][26],wa/Cb[62][26]);}
