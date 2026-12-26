#include "nodes.hpp"
int main(){load("gc6b.txt");int a=0,b=56;int ma[3]={2,16,18},na[3]={1,8,9},mb[3]={58,40,42},nb_[3]={57,48,49};
 u64 inter=~0ull;for(int i=0;i<3;i++)for(int j=0;j<3;j++){u64 G=1ull<<ma[i]|1ull<<mb[j];Node N=nodeEval(a,b,G,0);printf("gadgets %d %d ok %d core %d slots %d flags %zu exch %d\n",i,j,N.ok,pc(N.C1),pc(N.S),N.flag.size(),(int)allExch(a,b,G,N,na[i],nb_[j]));inter&=N.C1;{RLres&r=RCN.find(~(nbr(0)|nbr(56)|1ull|1ull<<56|kni(0)|kni(56)|G))->second;u64 W[3]={0,0,0};for(int y=0;y<4;y++)for(int x=0;x<3;x++){W[0]|=1ull<<(y*8+x+5);W[1]|=1ull<<((y+4)*8+x+5);W[2]|=1ull<<((y+2)*8+x+2);}printf("  designated windows usable: %d %d %d, men served %d\n",startWin(r,W[0]),startWin(r,W[1]),startWin(r,W[2]),r.amax);}if(i==j)show(~(nbr(0)|nbr(56)|1ull|1ull<<56|G),N.C1,a,b);}
 printf("intersection of cores %d\n",pc(inter));
 // tempo dominoes for the walk/schedule: try a list
 TT ts[]={{6,7,62,63},{5,6,61,62},{4,5,60,61},{7,15,63,55},{6,7,63,62},{3,4,59,60}};for(auto&t:ts){Node N=nodeEval(a,b,tm_(t),2);printf("T %d %d %d %d ok %d core %d flags %zu exch %d\n",t[0],t[1],t[2],t[3],N.ok,pc(N.C1),N.flag.size(),(int)allExch(a,b,tm_(t),N));}
}
