// checks a t6 class: every entry agrees with its moves (looked up through the ordinary probe). usage: ./ver6 class [step]
#include "tb6.hpp"
static TB tb;static TB5 T5;static TB6 T6;
static int ext(const Pos&y){int m=TB::men(y);return m==5?T5.get(y):m==6?T6.get(y):tb.get(y);}
int main(int a,char**av){init();tb.layout(2);{ifstream f("tb.bin",ios::binary);for(auto&q:tb.v)f.read((char*)q.data(),q.size());}for(size_t c=0;c<T5.cf.size();c++)T5.mapf(c);for(size_t c=0;c<T6.cl.size();c++)T6.mapf(c);
 int c=atoi(av[1]);size_t st=a>2?atol(av[2]):1;auto C=T6.cl[c];const int*ka=T6.pk[C.a],*kb=T6.pk[C.b];int na=T6.ps[C.a],nb=T6.ps[C.b];size_t bad=0,n=0;for(size_t e=0;e<C.n;e+=st){size_t r=e;int ib=r%nb;r/=nb;int ia=r%na;r/=na;int K1=r%25;r/=25;int q=r%15,t=r/15,K0=q/3*5+q%3;auto pa=T6.pl[C.a][ia],pb=T6.pl[C.b][ib];Pos x;memset(&x,0,sizeof x);x.t=t;auto put=[&](int s,int k,int z){if((x.o[0]|x.o[1])>>z&1)return false;x.o[s]|=1u<<z;x.p[s][k]|=1u<<z;return true;};
  bool ok=put(0,K,K0)&&put(1,K,K1)&&put(0,ka[0],pa[0])&&put(0,ka[1],pa[1])&&put(1,kb[0],pb[0])&&put(1,kb[1],pb[1])&&!chk(x,t^1);int g=T6.v[c][e>>2]>>(2*(e&3))&3;if(!ok){if(g)bad++;continue;}n++;if(T6.get(x)!=g)bad++;
  Mv l[200];int m=gen(x,l),best=0;for(int j=0;j<m;j++){Pos y=mk(x,l[j]);if(chk(y,t))continue;best=max(best,4-ext(y));}if(!best)best=chk(x,t)?1:2;if(best!=g){if(bad++<3)printf("bad %s table %d moves %d\n",fen(x).c_str(),g,best);}}
 printf("class %d: %zu positions, %zu wrong\n",c,n,bad);}
