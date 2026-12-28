// node graph of one pawn file (white pawn): nodes without unknown squares. usage: gr file out
#include "steps.hpp"
int main(int c,char**v){init();int f=atoi(v[1]);map<string,long> wh;vector<int> ok(64*64*8,0);long nn=0,nl=0;static S st[1];
 vector<array<int,3>> nodes;for(int r=1;r<7;r++)for(int a=0;a<64;a++)for(int b=0;b<64;b++){S s;if(!nodeState(a,b,r*8+f,0,s))continue;nl++;int id=(r*64+a)*64+b;ok[id]=s.U?2:1;nn+=!s.U;nodes.push_back({a,b,r});}
 printf("file %c: nodes %ld, without unknown squares %ld\n",'a'+f,nl,nn);fflush(stdout);
// extra edges: gr2 file out rank : every variant of a king step, with limits 1 and 2 for the reserve men; only with the pawn on that rank
 int R=atoi(v[3]);FILE*e=fopen(v[2],"a");long ne=0;for(auto&n:nodes){if(n[2]!=R)continue;int id=(n[2]*64+n[0])*64+n[1];S s;node(n[0],n[1],n[2]*8+f,0,s);
  for(int k=0;k<2;k++)FOR(to,KG[s.K[k]]){int a2=k?n[0]:to,b2=k?to:n[1];int id2=(n[2]*64+a2)*64+b2;if(!ok[id2])continue;for(int cp=1;cp<3;cp++)for(int vv=0;vv<4;vv++){for(int i=0;i<2;i++)capE[i]=capT[i]=cp;onlyV=vv;T t;if(kingStep(s,k,to,t)){ne++;fprintf(e,"%d %d",id,id2);t.a.out(e);}}}}
 fclose(e);printf("extra edges %ld\n",ne);}
