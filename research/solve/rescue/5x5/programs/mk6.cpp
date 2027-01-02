// builds t6/: all endings of king and two men against king and two men. usage: ./mk6 [first last]
#include "tb6.hpp"
#include <sys/stat.h>
static TB tb;static TB5 T5;static TB6 T6;static vector<uint8_t> cur;
// states while building: 0 not a position, 1 loss, 2 draw, 3 win, 4 new loss, 5 new win, 6 open but not lost, 7+k open with k moves left
static int ext(const Pos&y){int m=TB::men(y);return m==5?T5.get(y):T6.get(y);}
int main(int a,char**av){init();tb.layout(2);{ifstream f("tb.bin",ios::binary);for(auto&q:tb.v)f.read((char*)q.data(),q.size());}for(size_t c=0;c<T5.cf.size();c++)if(!T5.mapf(c))return puts("t5 missing"),1;mkdir("t6",0755);
 size_t F=a>1?atoi(av[1]):0,L=a>2?atoi(av[2]):T6.cl.size();
 for(size_t c=0;c<L;c++){if(T6.mapf(c)||c<F)continue;auto C=T6.cl[c];int A=C.a,B=C.b;const int*ka=T6.pk[A],*kb=T6.pk[B];int na=T6.ps[A],nb=T6.ps[B];time_t t0=time(0);cur.assign(C.n,0);bool sw=false;(void)sw;
  auto cell=[&](size_t i,auto&&f){size_t r=i;int ib=r%nb;r/=nb;int ia=r%na;r/=na;int K1=r%25;r/=25;int q=r%15;int t=r/15;f(t,q/3*5+q%3,K1,ia,ib);};(void)cell;
  size_t i=0;for(int t=0;t<2;t++)for(int q=0;q<15;q++){int K0=q/3*5+q%3;for(int K1=0;K1<25;K1++){if(K0==K1||(KA[K0]>>K1&1)){i+=(size_t)na*nb;continue;}for(int ia=0;ia<na;ia++){auto pa=T6.pl[A][ia];B32 o0=1u<<K0|1u<<pa[0]|1u<<pa[1];if(__builtin_popcount(o0)<3||o0>>K1&1){i+=nb;continue;}
    Pos w;memset(&w,0,sizeof w);w.t=t;w.o[0]=o0;w.p[0][K]=1u<<K0;w.p[0][ka[0]]|=1u<<pa[0];w.p[0][ka[1]]|=1u<<pa[1];w.p[1][K]=1u<<K1;
    for(int ib=0;ib<nb;ib++,i++){auto pb=T6.pl[B][ib];B32 o1=1u<<K1|1u<<pb[0]|1u<<pb[1];if(o1&o0||pb[0]==K1||pb[1]==K1)continue;Pos x=w;x.o[1]=o1;x.p[1][kb[0]]|=1u<<pb[0];x.p[1][kb[1]]|=1u<<pb[1];if(chk(x,t^1))continue;
     Mv l[200];int n=gen(x,l),pend=0,any=0;bool dr=false,win=false;for(int j=0;j<n;j++){Pos y=mk(x,l[j]);if(chk(y,t))continue;any++;if(!(x.o[t^1]>>l[j].d&1)&&!l[j].pr){pend++;continue;}int g=ext(y);if(g==1){win=true;break;}if(g==2)dr=true;}
     cur[i]=win?5:!any?(chk(x,t)?4:2):dr?(pend?6:2):pend?7+pend:4;}}}}
  time_t t1=time(0);int sweeps=0;for(bool ch=true;ch;sweeps++){ch=false;i=0;size_t blk=(size_t)na*nb;for(int t=0;t<2;t++)for(int q=0;q<15;q++){int K0=q/3*5+q%3;for(int K1=0;K1<25;K1++,i+=blk)for(size_t j=0;j<blk;j++){size_t e=i+j;if((j&7)==0&&j+8<=blk){U z;memcpy(&z,&cur[e],8);U y=z^0x0404040404040404ull,y2=z^0x0505050505050505ull;auto hz=[](U v){return (v-0x0101010101010101ull)&~v&0x8080808080808080ull;};if(!hz(y)&&!hz(y2)){j+=7;continue;}}
     int st=cur[e];if(st!=4&&st!=5)continue;ch=true;cur[e]=st==4?1:3;bool lost=st==4;int ia=j/nb,ib=j%nb;auto pa=T6.pl[A][ia],pb=T6.pl[B][ib];B32 occ=1u<<K0|1u<<K1|1u<<pa[0]|1u<<pa[1]|1u<<pb[0]|1u<<pb[1];int s=t^1;
     auto hit=[&](size_t y){uint8_t&u=cur[y];if(u<6)return;if(lost)u=5;else if(u>7&&--u==7)u=4;};
     auto fr=[&](int k,int z){B32 f;if(k==P){int d=z+(s?5:-5);f=(d>=5&&d<20)?1u<<d:0;}else f=k==N?NA[z]:k==K?KA[z]:k==B?0:0;if(k==::B)f=slide(z,occ,4,8);else if(k==R)f=slide(z,occ,0,4);else if(k==Q)f=slide(z,occ,0,8);return f&~occ;};
     if(s==0){for(B32 f=fr(K,K0);f;f&=f-1){int g=__builtin_ctz(f);if(g%5>2)continue;hit(T6.ix(c,s,g,K1,ia,ib));if(g%5==2&&K0%5!=2)hit(T6.ix(c,s,g,TB6::ms(K1),T6.pi[A][TB6::ms(pa[0])][TB6::ms(pa[1])],T6.pi[B][TB6::ms(pb[0])][TB6::ms(pb[1])]));}
      for(int m=0;m<2;m++)for(B32 f=fr(ka[m],pa[m]);f;f&=f-1){int g=__builtin_ctz(f);hit(T6.ix(c,s,K0,K1,m?T6.pi[A][pa[0]][g]:T6.pi[A][g][pa[1]],ib));}}
     else{for(B32 f=fr(K,K1);f;f&=f-1)hit(T6.ix(c,s,K0,__builtin_ctz(f),ia,ib));for(int m=0;m<2;m++)for(B32 f=fr(kb[m],pb[m]);f;f&=f-1){int g=__builtin_ctz(f);hit(T6.ix(c,s,K0,K1,ia,m?T6.pi[B][pb[0]][g]:T6.pi[B][g][pb[1]]));}}}}}
  vector<uint8_t> d((C.n+3)/4);size_t n[4]={};for(size_t e=0;e<C.n;e++){int u=cur[e];if(u>=6)u=2;d[e>>2]|=u<<(2*(e&3));n[u]++;}{ofstream o(TB6::fn(c)+".tmp",ios::binary);o.write((char*)d.data(),d.size());if(!o)return puts("write failed"),1;}rename((TB6::fn(c)+".tmp").c_str(),TB6::fn(c).c_str());T6.mapf(c);
  printf("%zu K%c%cvK%c%c loss %zu draw %zu win %zu  sweeps %d  %ld+%lds\n",c,"PNBRQ"[ka[0]],"PNBRQ"[ka[1]],"PNBRQ"[kb[0]],"PNBRQ"[kb[1]],n[1],n[2],n[3],sweeps,t1-t0,time(0)-t1);fflush(stdout);}
}
