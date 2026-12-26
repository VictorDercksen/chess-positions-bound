// King walk graph.  For canonical pairs (a,b): find tempo dominoes T valid for the node and for the neighbouring node, check the step.
#include "walk.hpp"
static vector<pair<int,int>> doms;
static vector<TT> randT(int a,int b,int a2,int b2,int n,mt19937&rng){u64 bl=nbr(a)|nbr(b)|1ull<<a|1ull<<b|nbr(a2)|nbr(b2)|1ull<<a2|1ull<<b2;vector<pair<int,int>> d;for(auto&p:doms)if(!(bl>>p.first&1)&&!(bl>>p.second&1)){int m=9;for(int k:{a,b,a2,b2})m=min(m,min(cheb(k,p.first),cheb(k,p.second)));if(m>=3)d.push_back(p);}
  // score: dominoes with many blocked or outside neighbours disturb the region least
  auto sc=[&](pair<int,int>p){int n=0;for(int s:{p.first,p.second})for(int k=0;k<8;k++){int X=s%8+DX8[k],Y=s/8+DY8[k];if(((X|Y)&~7)||(bl>>(Y*8+X)&1))n++;}return n;};
  sort(d.begin(),d.end(),[&](auto&x,auto&y){return sc(x)>sc(y);});vector<pair<int,TT>> v;for(size_t i=0;i<d.size();i++)for(size_t j=0;j<d.size();j++)if(i!=j){u64 A=1ull<<d[i].first|1ull<<d[i].second,B=1ull<<d[j].first|1ull<<d[j].second;if(A&B)continue;v.push_back({-(sc(d[i])+sc(d[j]))*8+(int)(rng()%16),TT{d[i].first,d[i].second,d[j].first,d[j].second}});}
  sort(v.begin(),v.end());vector<TT> r;for(size_t i=0;i<v.size()&&(int)i<n;i++)r.push_back(v[i].second);return r;}
int main(int argc,char**argv){load("gc6b.txt");mt19937 rng(7);for(int s=0;s<64;s++){if(s%8<7)doms.push_back({s,s+1});if(s<56)doms.push_back({s,s+8});}
  // reversed dominoes are the same reserved squares
  map<pair<int,int>,vector<pair<pair<int,int>,TT>>> E;int cnt=0,fail=0;vector<array<int,3>> good;
  FILE*f=fopen("steps.txt","w");
  for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(edge(a)&&edge(b)&&cheb(a,b)>=3){bool can=true;for(int g=0;g<8&&can;g++){if(make_pair(symm(a,g),symm(b,g))<make_pair(a,b))can=false;}if(!can)continue;// classes under D4 only (first king moves)
     for(int d=0;d<8;d+=2){int X=a%8+DX8[d],Y=a/8+DY8[d];if((X|Y)&~7)continue;int a2=Y*8+X;if(!edge(a2)||cheb(a2,b)<3)continue;
        bool ok=false;TT tt;u64 st1=0,st2=0;int best_=99,nok=0;for(auto&t:randT(a,b,a2,b,16,rng)){WNode N=wnode(a,b,t);if(!N.ok)continue;WNode M=wnode(a2,b,t);if(!M.ok)continue;if(!wstep(a,a2,b,t,N,M))continue;ok=true;tt=t;st1=N.stuck;st2=M.stuck;if(!st1&&!st2)break;best_=min(best_,pc(st1)+pc(st2));if(++nok>=3)break;}
        if(ok){fprintf(f,"%d %d %d %d %d %d %d %llu %llu\n",a,a2,b,tt[0],tt[1],tt[2],tt[3],(unsigned long long)st1,(unsigned long long)st2);cnt++;}else{fail++;printf("fail %c%d->%c%d with %c%d\n",'a'+a%8,a/8+1,'a'+a2%8,a2/8+1,'a'+b%8,b/8+1);}fflush(stdout);fflush(f);RCN.clear();}}
  printf("steps %d fail %d\n",cnt,fail);}
