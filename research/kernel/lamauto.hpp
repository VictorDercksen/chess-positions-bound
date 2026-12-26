#pragma once
#include "flow.hpp"
// lumped min-plus automaton for a weighted cost lam=(xw,cb,xb,cw); flows charged to edges, lump = "more than F flows"
struct LamAuto{ int n,ne,F,CAP,z;static const int INF=999;vector<array<int,4>>E;vector<int> ec;vector<vector<int>>X;vector<int>cls,rep; array<int,4> lam;
 LamAuto(const Local&L,array<int,4> lam_,int F_,int CAP_):F(F_),CAP(CAP_),lam(lam_){for(int a=0;a<=F;a++)for(int x=0;x<=F;x++)for(int y=0;y<=F;y++)for(int q=0;q<=F;q++)if(a+x+y+q<=F)E.push_back({a,x,y,q});ne=E.size();n=ne+1;for(int i=0;i<ne;i++){ec.push_back((E[i][0]+E[i][1])*lam[3]+(E[i][2]+E[i][3])*lam[1]);if(!ec.back()&&E[i]==array<int,4>{0,0,0,0})z=i;}ec.push_back((F+1)*min(lam[1],lam[3]));
  vector<int>T(L.t.size(),INF);for(size_t i=0;i<T.size();i++)for(auto&c:L.t[i])T[i]=min(T[i],lam[0]*c.xw+lam[1]*c.cb+lam[2]*c.xb+lam[3]*c.cw);
  X.assign(128,vector<int>(n*n,0));cls.assign(128,0);map<vector<int>,int>mc;for(int w=1;w<128;w++){for(int i=0;i<ne;i++)for(int j=0;j<ne;j++){int aw=E[i][0]+E[j][1],dw=E[i][1]+E[j][0],ab=E[i][2]+E[j][3],db=E[i][3]+E[j][2];int t=max({aw,dw,ab,db})<=L.M?T[L.key(w,aw,dw,ab,db)]:0;X[w][i*n+j]=t>=INF?INF:max(0,t-aw*lam[3]-ab*lam[1]);}auto it=mc.emplace(X[w],(int)rep.size());if(it.second)rep.push_back(w);cls[w]=it.first->second;}}
 vector<int> start()const{vector<int>v(n,INF);v[z]=0;return v;}
 vector<int> step(const vector<int>&v,int w,bool last=false)const{vector<int>u(n,INF);for(int i=0;i<n;i++)if(v[i]<INF)for(int j=0;j<n;j++){int x=X[w][i*n+j];if(x<INF)u[j]=min(u[j],v[i]+x+ec[j]);}for(int&x:u)if(x>CAP)x=INF;return u;}
 int eval(const int*word)const{auto v=start();for(int f=0;f<8;f++)v=step(v,word[f]);return min(v[z],CAP+1);}
};
