// determinised min-plus automaton for K = min number of captures; entries capped at CAP (cost>=CAP -> INF).
#include "flow.hpp"
int main(int argc,char**argv){int M=atoi(argv[1]),F=atoi(argv[2]),CAP=atoi(argv[3]);Local L(M);const int INF=99;
 vector<int>T(L.t.size(),INF);for(size_t i=0;i<T.size();i++)for(auto&c:L.t[i])T[i]=min<int>(T[i],c.cb+c.cw);
 vector<array<int,4>>E;for(int a=0;a<=F;a++)for(int x=0;x<=F;x++)for(int y=0;y<=F;y++)for(int z=0;z<=F;z++)if(a+x+y+z<=F)E.push_back({a,x,y,z});int n=E.size();
 vector<vector<int>>A(128,vector<int>(n*n,INF)); map<vector<int>,int> mc; vector<int> rep,mult; for(int w=1;w<128;w++){for(int i=0;i<n;i++)for(int j=0;j<n;j++){int aw=E[i][0]+E[j][1],dw=E[i][1]+E[j][0],ab=E[i][2]+E[j][3],db=E[i][3]+E[j][2];if(max({aw,dw,ab,db})<=M)A[w][i*n+j]=T[L.key(w,aw,dw,ab,db)];} if(!mc.count(A[w])){mc[A[w]]=rep.size();rep.push_back(w);mult.push_back(0);}mult[mc[A[w]]]++;}
 printf("edge configs %d, words 127, matrix classes %zu\n",n,rep.size());
 // unnormalised forward states per depth, entries >CAP -> INF
 set<vector<int>> cur;vector<int>v(n,INF);for(int i=0;i<n;i++)if(E[i]==array<int,4>{0,0,0,0})v[i]=0;cur.insert(v);
 for(int d=1;d<=8;d++){set<vector<int>>nx;set<vector<int>>norm;for(auto&s:cur)for(int r:rep){vector<int>u(n,INF);for(int i=0;i<n;i++)if(s[i]<INF)for(int j=0;j<n;j++)u[j]=min(u[j],s[i]+A[r][i*n+j]);int mn=INF;for(int&x:u){if(x>CAP)x=INF;mn=min(mn,x);}if(mn==INF)continue; if(d==8){continue;} nx.insert(u);for(int&x:u)if(x<INF)x-=mn;norm.insert(u);}
  if(d==8)break; printf("depth %d states %zu normalised %zu\n",d,nx.size(),norm.size());fflush(stdout);swap(cur,nx);if(cur.size()>400000)break;}
}
