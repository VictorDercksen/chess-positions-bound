// Lumping of pawn states: a state p at a file boundary is replaced by a state q that dominates it (every completion that is allowed
// for p is allowed for q with the same or larger limits), so the count can only grow. Chosen by estimated loss.
#pragma once
#include "pst.h"
struct Lump{ vector<vector<int>> rep; // rep[d][p]
 static bool le8(const PS&S,const PS::P&p,const PS::P&q){return p.a>=q.a&&p.b>=q.b&&S.SL+p.f-2*p.a-2*p.b<=S.SL+q.f-2*q.a-2*q.b&&p.tm<=q.tm;}
 // apply to S. eps: total estimated relative loss allowed per depth
 Lump(PS&S,const string&val8,double eps,bool log=true){int n8=S.st[8].size();vector<vector<double>> N(9),B(9);vector<double> v(n8);{ifstream f(val8);for(double&x:v)f>>x;}
  double C6[7]={1,6,15,20,15,6,1};vector<double> wm(S.wg.size(),0);for(int x=1;x<128;x++)wm[S.wgOf[x]]+=C6[31-__builtin_clz(x)];
  for(int d=0;d<=8;d++)N[d].assign(S.st[d].size(),0),B[d].assign(S.st[d].size(),0);N[0][0]=1;for(int d=0;d<8;d++)for(size_t p=0;p<S.st[d].size();p++)for(size_t g=0;g<wm.size();g++){int t=S.tr[d][p][g];if(t>=0)N[d+1][t]+=N[d][p]*wm[g];}
  double tot=0;for(int p=0;p<n8;p++){B[8][p]=N[8][p]>0?v[p]/N[8][p]:0;tot+=v[p];}
  for(int d=7;d>=0;d--)for(size_t p=0;p<S.st[d].size();p++)for(size_t g=0;g<wm.size();g++){int t=S.tr[d][p][g];if(t>=0)B[d][p]+=B[d+1][t]*wm[g];}
  vector<vector<char>> le;{le.assign(n8,vector<char>(n8));for(int p=0;p<n8;p++)for(int q=0;q<n8;q++)le[p][q]=le8(S,S.st[8][p],S.st[8][q]);}
  rep.resize(9);auto sel=[&](int d){int n=S.st[d].size();rep[d].resize(n);iota(rep[d].begin(),rep[d].end(),0);vector<int> o(n);iota(o.begin(),o.end(),0);vector<char> dead(n,0),used(n,0);
    vector<array<double,2>> best(n);vector<pair<double,pair<int,int>>> c;for(int p=0;p<n;p++){int bq=-1;double bc=1e300;for(int q=0;q<n;q++)if(q!=p&&le[p][q]&&!(le[q][p]&&q>p)){double x=N[d][p]*max(B[d][q]-B[d][p],0.);if(x<bc)bc=x,bq=q;}if(bq>=0)c.push_back({bc,{p,bq}});}
    // greedy, cheapest first; chains are followed to the final representative and the true cost is used
    sort(c.begin(),c.end());double spent=0;int k=0;vector<double> Nn=N[d];
    for(auto&e:c){int p=e.second.first;double bc=1e300;int bq=-1;for(int q=0;q<n;q++)if(q!=p&&!dead[q]&&le[p][q]&&!(le[q][p]&&q>p)){double x=Nn[p]*max(B[d][q]-B[d][p],0.);if(x<bc)bc=x,bq=q;}if(bq<0||spent+bc>eps*tot)continue;spent+=bc;dead[p]=1;Nn[bq]+=Nn[p];rep[d][p]=bq;k++;}
    for(int p=0;p<n;p++){int q=p;while(rep[d][q]!=q)q=rep[d][q];rep[d][p]=q;}
    if(log)fprintf(stderr,"depth %d: %d -> %d states, estimated loss %.4f\n",d,n,n-k,spent/tot);};
  for(int d=8;d>=1;d--){if(d<8){int n=S.st[d].size();vector<vector<char>> l2(n,vector<char>(n));for(int p=0;p<n;p++)for(int q=0;q<n;q++){bool ok=true;for(size_t g=0;g<wm.size()&&ok;g++){int x=S.tr[d][p][g],y=S.tr[d][q][g];if(x>=0&&(y<0||!le[x][y]))ok=false;}l2[p][q]=ok;}le.swap(l2);}
   sel(d);}
  // rebuild the tables with the representatives only (reachable ones)
  vector<vector<int>> nid(9);vector<vector<PS::P>> st2(9);vector<vector<vector<int>>> tr2(8);vector<int> cur{0};st2[0]=S.st[0];
  for(int d=0;d<8;d++){vector<int> id(S.st[d+1].size(),-1),nx;for(int p:cur){vector<int> t=S.tr[d][p];for(int&x:t)if(x>=0){x=rep[d+1][x];if(id[x]<0){id[x]=nx.size();nx.push_back(x);st2[d+1].push_back(S.st[d+1][x]);}x=id[x];}tr2[d].push_back(t);}cur.swap(nx);}
  S.st=st2;S.tr=tr2;if(log){fprintf(stderr,"states after lumping:");for(auto&x:S.st)fprintf(stderr," %zu",x.size());size_t rows=0;fprintf(stderr,"  rows:");for(auto&x:S.st){rows=0;for(auto&p:x)rows+=p.mm+1;fprintf(stderr," %zu",rows);}fprintf(stderr,"\n");}}
};
