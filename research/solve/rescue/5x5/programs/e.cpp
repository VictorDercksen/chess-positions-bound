#include "eng.hpp"
int main(int c,char**v){init();zinit();Eng e(24);Pos p=parse(c>2?v[2]:START);int D=atoi(v[1]);Mv l[200];Pos y[200];int n=legal(p,l,y);
 for(int i=0;i<n;i++){int s=0;for(int d=1;d<=D;d++)s=-e.go(y[i],d,-32000,32000,1,hsh(y[i]));printf("%c%d%c%d %d   nodes %.0fM\n",'a'+l[i].s%5,l[i].s/5+1,'a'+l[i].d%5,l[i].d/5+1,s,e.nodes/1e6);fflush(stdout);}}
