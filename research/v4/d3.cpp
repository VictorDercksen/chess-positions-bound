#include "eng5.hpp"
int main(int ac,char**av){ini();int a=sq(av[1]),b=sq(av[2]),c=atoi(av[3]),z=sq(av[4]);St S;closed(S,a,b,0,0);purge(S);if(ac>5){S.gh[c]=sq(av[5]);settle(S);}puts(show(S).c_str());
 for(int i=0;i<8;i++)if(S.id[z]>>i&1){BUDGET=5000;St T=S;T.id[z]=1<<i;T.mb&=~bb(z);u64 sh;bool g=emptyN(T,z,1,sh);printf("%c empty %d\n%s","QRBNqrbn"[i],g,show(T).c_str());if(g)for(int km:{15,11,8,3,2,4}){St U=T;bool p=put(U,z,c,km);printf(" put %d: %d",km,p);if(p){FOR(q,sh)printf(" rem %d",rem(U,q));}puts("");}
  // by hand
  int k=S.K[c],e=dirOf(k,z);for(int j=1;j<RL[k][e];j++){int q=RY[k][e][j];for(int km:CLS){St T2=S;T2.id[z]=1<<i;bool p=put(T2,q,c,km);printf("shield %s class %d: %d",nm(q).c_str(),km,p);if(p){bool r=rem(T2,z);printf(" rem %d",r);if(!r){St Q=S;Q.id[z]=1<<i;put(Q,q,c,km);wipe(Q,z);printf(" safe %d room %d nR %d R %d",safe(Q),room(Q,1),Q.nR,pc(Q.R));}}puts("");}}
  break;}}
