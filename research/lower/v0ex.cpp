#include "exch2.hpp"
int main(){load("gc6b.txt");int a=0,b=56;int ma[3]={2,16,18},na[3]={1,8,9},mb[3]={58,40,42},nb_[3]={57,48,49};worstRoom=99;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++){if((i==3)!=(j==3))continue;u64 G=i==3?tm_(TT{6,7,62,63}):1ull<<ma[i]|1ull<<mb[j];int nf=i==3?18:20;Node N=nodeEval(a,b,G,i==3?2:0);bool ok=N.ok&&N.flag.empty();for(int c:na)if(i==3||c!=na[i])ok=ok&&exch2(a,b,c,N,nf);for(int c:nb_)if(j==3||c!=nb_[j])ok=ok&&exch2(b,a,c,N,nf);printf("%d %d %s, worst spare room %d\n",i,j,ok?"ok":"FAIL",worstRoom);}}
