// win/draw/loss tables for 5x5 chess, up to 4 men. value for the side to move: 0 illegal, 1 loss, 2 draw, 3 win
#pragma once
#include "mini.hpp"
struct TB{map<vector<int>,int> id;vector<vector<int>> cf;vector<vector<uint8_t>> v;
 static int men(const Pos&x){return __builtin_popcount(x.o[0]|x.o[1]);}
 // config: sorted list of 6*c+k for non-king men. index: stm, K, k, others
 bool key(const Pos&x,int&c,size_t&ix)const{vector<int> l;size_t i=x.t;i=i*25+__builtin_ctz(x.p[0][K]);i=i*25+__builtin_ctz(x.p[1][K]);for(int a=0;a<2;a++)for(int k=0;k<5;k++)for(B32 b=x.p[a][k];b;b&=b-1){l.push_back(6*a+k);i=i*25+__builtin_ctz(b);}auto it=id.find(l);if(it==id.end())return false;c=it->second;ix=i;return true;}
 int get(const Pos&x)const{int c;size_t i;if(!key(x,c,i))return -1;return v[c][i];}
 void layout(int extra){dry=true;build(extra);dry=false;}bool dry=false;
 void build(int extra){id.clear();cf.clear();v.clear();vector<vector<int>> L;L.push_back({});int T[10]={0,1,2,3,4,6,7,8,9,10};if(extra>=1)for(int a:T)L.push_back({a});if(extra>=2)for(int i=0;i<10;i++)for(int j=i;j<10;j++)L.push_back({T[i],T[j]});
  auto pw=[](const vector<int>&q){int n=0;for(int a:q)n+=a%6==0;return n;};stable_sort(L.begin(),L.end(),[&](auto&a,auto&b){return make_pair(a.size(),pw(a))<make_pair(b.size(),pw(b));});
  for(auto&q:L){id[q]=cf.size();cf.push_back(q);}
  for(size_t c=0;c<cf.size();c++){auto&q=cf[c];size_t n=1250;for(size_t i=0;i<q.size();i++)n*=25;v.emplace_back(n,0);if(dry)continue;vector<uint32_t> op;
   auto dec=[&](size_t i,Pos&x){int s[4];size_t r=i;for(int j=q.size()-1;j>=0;j--){s[j]=r%25;r/=25;}int k1=r%25;r/=25;int k0=r%25;int t=r/25;memset(&x,0,sizeof x);x.t=t;auto put=[&](int a,int k,int z){if((x.o[0]|x.o[1])>>z&1)return false;x.o[a]|=1u<<z;x.p[a][k]|=1u<<z;return true;};if(!put(0,K,k0)||!put(1,K,k1))return false;for(size_t j=0;j<q.size();j++){int a=q[j]/6,k=q[j]%6;if(k==P&&(s[j]/5==0||s[j]/5==4))return false;if(!put(a,k,s[j]))return false;}return !chk(x,t^1);};
   for(size_t i=0;i<n;i++){Pos x;if(dec(i,x)){v[c][i]=2;op.push_back(i);}}
   bool ch=true;while(ch){ch=false;size_t w=0;for(uint32_t i:op){Pos x;dec(i,x);Mv l[200];Pos y[200];int m=legal(x,l,y);int r=m?1:(chk(x,x.t)?1:2);for(int j=0;j<m&&r!=3;j++){int g=get(y[j]);if(g==1)r=3;else if(g==2)r=2;}if(r!=2){v[c][i]=r;ch=true;if(q.size()==2&&q[0]==q[1]){Pos z;int cc;size_t ii;if(key(x,cc,ii)&&ii!=i)v[c][ii]=r;}}else op[w++]=i;}op.resize(w);}
  }}
};
