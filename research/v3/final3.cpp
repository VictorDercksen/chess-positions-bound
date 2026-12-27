// final nodes (a1,a8,H): from every state of the node to the final set-up of the schedules: b1 N, a2 R, b2 B, tempo rook h1/g1, the same for Black (home pawns stay).  usage: final3 [k]  all sets of at most k home pawns, at most one per file pair
#include "eng3.hpp"
int main(int ac,char**av){ini();int kk=ac>1?atoi(av[1]):1;int bad=0,tot=0;u64 minR=64;
 for(int code=0;code<625;code++){u64 pw=0,pb=0;int c=code,k=0;for(int p=0;p<4;p++){int q=c%5;c/=5;if(q){k++;int f=2*p+(q-1)%2;if(q<=2)pw|=bb(8+f);else pb|=bb(48+f);}}if(k>kk)continue;tot++;
  St S;bool ok=closed(S,0,56,pw,pb,true);string w="node";
  int sqs[6]={1,8,9,57,48,49},km[6]={8,2,4,8,2,4};
  if(ok){vector<int> o={0,1,2,3,4,5};bool any=false;do{St T=S;bool g=true;for(int j:o)if(!((pw|pb)>>sqs[j]&1)&&!exchange(T,j/3,sqs[j],km[j],true)){g=false;w="exchange "+nm(sqs[j]);break;}
     if(!g)continue;u64 X=bb(6)|bb(7)|bb(62)|bb(63);if(!settle(T,X)||((T.R|T.U)&X)){w="tempo squares";continue;}
     Vis v=viss(T);for(int i=0;i<2&&g;i++){int h=i?63:7,t=i?62:6;u64 ps=T.pass(),st=stops(T,v,1,i);if(!(st>>h&1)||!(st>>t&1)||!(flood(1,T.R,ps,st)>>h&1))g=false;}if(!g){w="tempo rooks";continue;}
     any=true;S=T;break;}while(next_permutation(o.begin(),o.end()));ok=any;}
  if(ok&&S.U){printf("locked %s\n",show(S).c_str());ok=false;w="locked";}
  if(!ok){bad++;string a,b;FOR(z,pw)a+=nm(z);FOR(z,pb)b+=nm(z);printf("FAIL W %s B %s: %s\n",a.c_str(),b.c_str(),w.c_str());}else minR=min<u64>(minR,pc(S.R));}
 printf("sets %d failures %d smallest region %d\n",tot,bad,(int)minR);}
