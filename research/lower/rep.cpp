// repeat the checks of steps.txt with exch3 (shield colours, normal form); output steps3.txt: a a2 b t0..t3 stuckP stuckQ level(1,2) exB(0,1,2: neighbours of b at P)
#include "exch3.hpp"
int main(){load("gc6b.txt");ifstream f("steps.txt");string l;FILE*o=fopen("steps3.txt","w");int n=0,g=0;while(getline(f,l)){istringstream is(l);int a,a2,b;TT t;is>>a>>a2>>b>>t[0]>>t[1]>>t[2]>>t[3];WNode P=wnode(a,b,t),Q=wnode(a2,b,t);if(!P.ok||!Q.ok){puts("node?");continue;}int s=step3(a,a2,b,t,P,Q);int e=allEx(b,a,P),ea=allEx(a,b,P);n++;g+=s>0;printf("%c%d->%c%d (%c%d) d%d level %d exA %d exB %d\n",'a'+a%8,a/8+1,'a'+a2%8,a2/8+1,'a'+b%8,b/8+1,min(cheb(a,b),cheb(a2,b)),s,ea,e);fflush(stdout);
  fprintf(o,"%d %d %d %d %d %d %d %llu %llu %d %d %d\n",a,a2,b,t[0],t[1],t[2],t[3],(unsigned long long)P.stuck,(unsigned long long)Q.stuck,s,ea,e);fflush(o);RCN.clear();}
 printf("%d steps, %d ok\n",n,g);}
