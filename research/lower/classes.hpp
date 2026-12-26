#pragma once
// reader for classC.txt
#include "phase.hpp"
struct RowC{int g,u,acc;u64 X;};
struct ClassC{int a,b,orb,A0;u64 C0;vector<int> L;vector<u64> W;vector<int> ord;vector<pair<int,int>> D;map<string,RowC> T[2];King K[2];};
static vector<ClassC> readClasses(const char*fn){vector<ClassC> v;ifstream f(fn);string l;while(getline(f,l)){istringstream is(l);string t;is>>t;if(t=="CLASS"){v.emplace_back();auto&c=v.back();unsigned long long m;is>>c.a>>c.b>>c.orb>>m>>c.A0;c.C0=m;c.K[0]=mkKing(c.a);c.K[1]=mkKing(c.b);}
   else if(t=="L"){auto&c=v.back();int x;while(is>>x)c.L.push_back(x);int k=0;for(int i=0;i<2;i++)for(auto&r:c.K[i].r)r.L=c.L[k++];}
   else if(t=="W"){unsigned long long m;while(is>>m)v.back().W.push_back(m);}else if(t=="ORD"){int x;while(is>>x)v.back().ord.push_back(x);}
   else if(t=="D"){int x,y;while(is>>x>>y)v.back().D.push_back({x,y});}
   else if(t=="T"){auto&c=v.back();int n;is>>n;int i=c.T[0].empty()&&true?0:1;if(!c.T[0].empty())i=1;for(int k=0;k<n;k++){getline(f,l);istringstream js(l);string s;RowC r;unsigned long long x;js>>s>>r.g>>r.u>>r.acc>>x;r.X=x;c.T[i][s+(char)('A'+r.g+1)]=r;}}}
  return v;}
