// pointwise test: for random pawn columns the lumped automaton ends in a state whose limits are at least the true ones
#include "lump.h"
int main(){PS S(5,true),T(5,true);Lump L(T,"val8_5.txt",.0005);KAuto K(1,5,true);mt19937_64 g(3);long n=0,eq=0,kept=0,deadok=0;for(long t=0;t<30000000;t++){int w[8],a=0,b=0,f=0;int lam=1+g()%14;for(int x=0;x<8;x++){w[x]=1;int u=0;for(int y=0;y<6;y++)if((int)(g()>>30&63)<lam*2){bool c=g()>>40&1;w[x]=2*w[x]+c;if(c)a++,u++;else{b++;if(u)u--,f++;}}}
  int p=0;for(int d=0;d<8&&p>=0;d++)p=T.tr[d][p][T.wgOf[w[d]]];bool any=false;int k=S.lim(a,b,f,K.eval(w));if(a<=8&&b<=8)for(int m=0;m<=15;m++)for(int d=0;d<=15;d++)if(S.val(a,b,f,m,d,k)){any=true;break;}
  if(!any)continue;n++;if(p<0){puts("LOST STATE");return 1;}auto&s=T.st[8][p];bool ok=s.a<=a&&s.b<=b&&s.f-2*s.a-2*s.b>=f-2*a-2*b;for(int m=0;m<=15&&ok;m++)for(int d=0;d<=15;d++)if(S.val(a,b,f,m,d,k)&&!(T.val(s.a,s.b,s.f,m,d,s.tm)&&m<=s.mm))ok=false;if(!ok){puts("VIOLATION");return 1;}kept++;eq+=s.a==a&&s.b==b&&s.f==f;}
 printf("%ld random column vectors, no violation, %ld end in their own (a,b,f)\n",n,eq);}
