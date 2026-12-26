#define main main2
#include "rect.cpp"
#undef main
int main(){load("gc6b.txt");u64 R=0;for(int y=0;y<3;y++)for(int x=0;x<5;x++)R|=1ull<<(y*8+x);Reg r;bool b=build(R,12,r);printf("%d\n",b);for(int i=0;i<60;i++)if(r.in[i]){printf("win %d:",i);for(size_t t=0;t<TR.size();t++)if(!(r.F[i]>>t&1))printf(" %d%d%d",TR[t][0],TR[t][1],TR[t][2]);puts("");}
 for(int i=0;i<60;i++)if(!(WN[i].mask&~R))printf("%d in %d\n",i,r.in[i]);
 }
struct X{X(){load("gc6b.txt");u64 A=WN[0].mask,B=WN[1].mask;for(size_t t=0;t<TR.size();t++)if(!okL(TR[t],fam[1][0],A&~B,A&B,B&~A,-1,12))printf("f%d%d%d ",TR[t][0],TR[t][1],TR[t][2]);puts("");int d=pc(A&DK),l=pc(A&~DK);printf("%d %d\n",d,l);}}x;
