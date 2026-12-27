#include "l3.hpp"
using namespace L3;
int main(){initg();L3::init();load("../lower/classV1.txt");auto find=[&](const char*p){int a=p[0]-'a'+8*(p[1]-'1'),b=p[2]-'a'+8*(p[3]-'1');for(size_t i=0;i<WN.size();i++)if(__builtin_ctzll(WN[i].m)==a&&63-__builtin_clzll(WN[i].m)==b)return (int)i;return -1;};
 map<int,vector<const char*>> Q={{69,{"a4d6","b4d7","b5d8","a5c8","a4c7","a5d7","b4e6","c3e6","c4f6"}},{88,{"e1h3","f1h4","f2h5","e2g5","d2g4","e3h5","e1g4","e2h4"}},{122,{"a6d8","a5c8","a4c7","b6e8"}}};
 for(auto&q:Q){auto&c=CF[q.first];vector<int> w;for(auto p:q.second)w.push_back(find(p));for(int N:{c.A0}){Sys S;bool ok=fix(c.C0,{4,4,N},w,S);printf("%d: %d kept %zu of %zu\n",q.first,ok,S.ws.size(),w.size());for(int i:S.ws)printf("  %d fam %d",i,PC((u64)S.F[i])+PC((u64)(S.F[i]>>64)));puts("");
  // first violation in the full families
  for(int i:w){int m=0;for(int k=0;k<12;k++)if(!(c.C0>>WN[i].sq[k]&1))m|=1<<k;printf("   window %d mask %d fam size %d\n",i,m,PC((u64)FAM[m])+PC((u64)(FAM[m]>>64)));}}}}
