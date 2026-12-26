#pragma once
#include "flow.hpp"
// K automaton. Edge configurations = flows with total<=F, plus (if lump) one configuration "more than F" treated soundly:
// a lumped edge costs F+1 captures and imposes no constraint on the two files beside it except cost >= 0.
struct KAuto{ int n,CAP; static const int INF=99; vector<array<int,4>>E; vector<vector<int>>A; vector<int> cls; vector<int> rep; // cls[word]
 // layered automaton
 vector<vector<vector<int>>> S; vector<vector<vector<int>>> D; // S[d]=state vectors, D[d][s][cls]=next (-1 dead => value CAP+1)
 vector<vector<int>> mid; vector<int> msize; vector<int> outv; // minimised ids
 KAuto(int F,int CAP_,bool lump):CAP(CAP_){ int M=2*F;Local L(max(M,CAP));int MM=L.M;
  vector<int>T(L.t.size(),INF);for(size_t i=0;i<T.size();i++)for(auto&c:L.t[i])T[i]=min<int>(T[i],c.cb+c.cw);
  for(int a=0;a<=F;a++)for(int x=0;x<=F;x++)for(int y=0;y<=F;y++)for(int z=0;z<=F;z++)if(a+x+y+z<=F)E.push_back({a,x,y,z}); int ne=E.size(); n=ne+lump;
  // cost convention: an arrival costs 1 at the file of arrival (already inside T)
  A.assign(128,vector<int>(n*n,INF));cls.assign(128,-1);map<vector<int>,int>mc;
  for(int w=1;w<128;w++){for(int i=0;i<ne;i++)for(int j=0;j<ne;j++){int aw=E[i][0]+E[j][1],dw=E[i][1]+E[j][0],ab=E[i][2]+E[j][3],db=E[i][3]+E[j][2];if(max({aw,dw,ab,db})<=MM)A[w][i*n+j]=T[L.key(w,aw,dw,ab,db)];}
   if(lump){ // lump: pay F+1 when entered; the arrivals on a neighbouring normal edge still cost at least their number
    int l=ne;for(int j=0;j<ne;j++){A[w][l*n+j]=E[j][1]+E[j][3];A[w][j*n+l]=F+1+E[j][0]+E[j][2];}A[w][l*n+l]=F+1;}
   auto it=mc.find(A[w]);if(it==mc.end()){mc[A[w]]=rep.size();cls[w]=rep.size();rep.push_back(w);}else cls[w]=it->second;}
  int z=0;for(int i=0;i<ne;i++)if(E[i]==array<int,4>{0,0,0,0})z=i;
  S.resize(9);D.resize(8);vector<int>v(n,INF);v[z]=0;S[0]={v};
  for(int d=0;d<8;d++){map<vector<int>,int>id;D[d].resize(S[d].size());for(size_t s=0;s<S[d].size();s++)for(int r:rep){vector<int>u(n,INF);for(int i=0;i<n;i++)if(S[d][s][i]<INF)for(int j=0;j<n;j++)u[j]=min(u[j],S[d][s][i]+A[r][i*n+j]);int mn=INF;for(int&x:u){if(x>CAP)x=INF;mn=min(mn,x);}
     if(d==7){int k=u[z];u.assign(1,k);mn=k;} auto it=id.find(u);if(it==id.end()){it=id.emplace(u,(int)S[d+1].size()).first;S[d+1].push_back(u);}D[d][s].push_back(it->second);}}
  // minimise backwards
  mid.resize(9);msize.assign(9,0);for(auto&x:S[8])outv.push_back(min(x[0],CAP+1));mid[8].resize(S[8].size());for(size_t i=0;i<S[8].size();i++)mid[8][i]=i;msize[8]=S[8].size();
  for(int d=7;d>=0;d--){map<vector<int>,int>id;mid[d].resize(S[d].size());for(size_t s=0;s<S[d].size();s++){vector<int>k;for(int t:D[d][s])k.push_back(t<0?-1:mid[d+1][t]);auto it=id.emplace(k,(int)id.size()).first;mid[d][s]=it->second;}msize[d]=id.size();}
 }
 int eval(const int*word)const{int s=0;for(int d=0;d<8;d++){s=D[d][s][cls[word[d]]];if(s<0)return CAP+1;}return outv[s];} // min(K,CAP+1)
};
