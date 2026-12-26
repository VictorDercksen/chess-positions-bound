#include "lamauto.hpp"
#include "board.hpp"
int main(int argc,char**argv){int F=atoi(argv[1]);Local L(6);vector<array<int,4>> ls={{0,1,0,1},{0,2,1,1},{1,1,0,2},{1,2,0,1},{0,1,1,2},{0,1,0,0},{0,0,0,1},{1,1,1,1}};
 vector<Pos>ps;vector<double>wt;vector<char>lg;ifstream in("survInv.txt");double w,tot=0;string l,b,t,c,e;while(in>>w>>l>>b>>t>>c>>e){Pos q;parse(b,t,q);ps.push_back(q);wt.push_back(w*8.7267131698862e45/500000);tot+=wt.back();lg.push_back(l=="L");}
 vector<char>dead(ps.size(),0);for(auto lam:ls){LamAuto A(L,lam,F,12);map<array<int,8>,int>memo;int lr=0;double alone=0;for(size_t i=0;i<ps.size();i++){auto&q=ps[i];array<int,8>k;copy(q.word,q.word+8,k.begin());auto it=memo.find(k);int g=it!=memo.end()?it->second:(memo[k]=A.eval(q.word));int av=lam[0]*q.m[0]+lam[1]*(q.m[0]+q.d[0])+lam[2]*q.m[1]+lam[3]*(q.m[1]+q.d[1]);if(g>av&&g<=12){alone+=wt[i];lr+=lg[i];if(!dead[i]){dead[i]=1;tot-=wt[i];}}}
  printf("F=%d lam(%d,%d,%d,%d) classes %zu alone removes %.3e, cumulative %.4e legalrej %d\n",F,lam[0],lam[1],lam[2],lam[3],A.rep.size(),alone,tot,lr);fflush(stdout);}}
