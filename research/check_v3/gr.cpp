// node graph of one pawn file (white pawn): nodes without unknown squares. usage: gr file out
#include "steps.hpp"
int main(int c,char**v){init();int f=atoi(v[1]);FILE*o=fopen(v[2],"w");map<string,long> wh;vector<int> ok(64*64*8,0);long nn=0,nl=0;static S st[1];
 vector<array<int,3>> nodes;for(int r=1;r<7;r++)for(int a=0;a<64;a++)for(int b=0;b<64;b++){S s;if(!nodeState(a,b,r*8+f,0,s))continue;nl++;int id=(r*64+a)*64+b;ok[id]=s.U?2:1;nn+=!s.U;nodes.push_back({a,b,r});}
 printf("file %c: nodes %ld, without unknown squares %ld\n",'a'+f,nl,nn);fflush(stdout);
 // edges u -> v
 map<int,vector<int>> rev;map<pair<int,int>,Acc> ac;long ne=0;
 for(auto&n:nodes){int id=(n[2]*64+n[0])*64+n[1];S s;node(n[0],n[1],n[2]*8+f,0,s);T t;
  for(int k=0;k<2;k++)FOR(to,KG[s.K[k]]){int a2=k?n[0]:to,b2=k?to:n[1];int id2=(n[2]*64+a2)*64+b2;if(!ok[id2])continue;W="";if(kingStep(s,k,to,t)){rev[id2].push_back(id);ac[{id,id2}]=t.a;ne++;}else wh[string("K ")+W]++;}
  if(n[2]>1){int id2=((n[2]-1)*64+n[0])*64+n[1];if(ok[id2]){W="";if(pawnBack(s,t)){rev[id2].push_back(id);ac[{id,id2}]=t.a;ne++;}else wh[string("P ")+W]++;}}}
 printf("edges %ld\n",ne);for(auto&w:wh)printf("  %s %ld\n",w.first.c_str(),w.second);
 // store the edges with their demands
 FILE*e=fopen((string(v[2])+".edges").c_str(),"w");for(auto&x:ac){fprintf(e,"%d %d",x.first.first,x.first.second);x.second.out(e);}fclose(e);fclose(o);}
