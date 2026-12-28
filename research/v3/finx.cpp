// final nodes: can every neighbour be exchanged (all kinds leave, any own man or at least any Q R N enters) without side changes?
#include "eng3.hpp"
int main(){ini();for(int f=0;f<8;f++){St S;if(!closed(S,0,56,bb(8+f),0,true)){puts("no node");continue;}printf("%c:",'a'+f);for(int i=0;i<2;i++)FOR(z,nbrs(S,i)&S.F&~CORN){NLOG=0;NEUTOK=false;St T=S;bool a=exchange(T,i,z,15,false);u64 l1=NLOG;T=S;NLOG=0;bool b=exchange(T,i,z,11,false);NEUTOK=true;T=S;NLOG=0;bool c=exchange(T,i,z,11,false);printf(" %s %d%d%s",nm(z).c_str(),a&&!l1,b,b?"":c?"(with side change)":"(NO)");}puts("");}}
