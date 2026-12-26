// score linear functionals: reject if lambda.available < min over flows lambda.cost
#include "board.hpp"
const int INF=1000;
int main(int argc,char**argv){ int M=4,F=2; Local L(M); // flows per colour per edge total<=F (heuristic exploration only; min over restricted flows is an upper bound of the true min)
 struct R{double w;int cls;}; vector<Pos> ps;vector<double> wt;vector<char> lab; ifstream in("survInv.txt");double w;string l,b,t,c,e; while(in>>w>>l>>b>>t>>c>>e){Pos q;parse(b,t,q);ps.push_back(q);wt.push_back(w*8.7267131698862e45/500000);lab.push_back(l=="L");}
 vector<array<int8_t,4>> E; for(int a=0;a<=F;a++)for(int x=0;x+a<=F;x++)for(int y=0;y<=F;y++)for(int z=0;z+y<=F;z++)E.push_back({(int8_t)a,(int8_t)x,(int8_t)y,(int8_t)z}); int n=E.size();
 vector<array<int,4>> lams; int W=argc>1?atoi(argv[1]):2; for(int a=0;a<=W;a++)for(int b=0;b<=W;b++)for(int c=0;c<=W;c++)for(int d=0;d<=W;d++)if(a+b+c+d&&__gcd(__gcd(a,b),__gcd(c,d))==1)lams.push_back({a,b,c,d});
 vector<vector<char>> rej(lams.size()); 
 for(size_t li=0;li<lams.size();li++){auto lam=lams[li]; vector<int> T(L.t.size(),INF); for(size_t i=0;i<T.size();i++)for(auto&c:L.t[i])T[i]=min(T[i],lam[0]*c.xw+lam[1]*c.cb+lam[2]*c.xb+lam[3]*c.cw);
  vector<vector<int>> A(128); // word transition matrices
  map<array<int,8>,int> memo; auto mat=[&](int w)->vector<int>&{auto&m=A[w];if(m.empty()){m.assign(n*n,INF);for(int i=0;i<n;i++)for(int j=0;j<n;j++){int aw=E[i][0]+E[j][1],dw=E[i][1]+E[j][0],ab=E[i][2]+E[j][3],db=E[i][3]+E[j][2];if(max({aw,dw,ab,db})<=M)m[i*n+j]=T[L.key(w,aw,dw,ab,db)];}}return m;};
  int zero=0;for(int i=0;i<n;i++)if(E[i]==array<int8_t,4>{0,0,0,0})zero=i;
  for(auto&q:ps){array<int,8>k;copy(q.word,q.word+8,k.begin());auto it=memo.find(k);int g;if(it!=memo.end())g=it->second;else{vector<int>v(n,INF),u;v[zero]=0;for(int f=0;f<8;f++){auto&m=mat(k[f]);u.assign(n,INF);for(int i=0;i<n;i++)if(v[i]<INF)for(int j=0;j<n;j++)u[j]=min(u[j],v[i]+m[i*n+j]);swap(u,v);}g=v[zero];memo[k]=g;}
   int av=lam[0]*q.m[0]+lam[1]*(q.m[0]+q.d[0])+lam[2]*q.m[1]+lam[3]*(q.m[1]+q.d[1]); rej[li].push_back(g>av);}
 }
 double tot=0;for(double x:wt)tot+=x; vector<char> dead(ps.size(),0);
 for(size_t li=0;li<lams.size();li++){double s=0;for(size_t i=0;i<ps.size();i++)if(rej[li][i])s+=wt[i]; if(lams[li]==array<int,4>{1,1,1,1})printf("(1,1,1,1) alone %.3e\n",tot-s);}
 for(int step=0;step<12;step++){double best=0;int bi=-1;for(size_t li=0;li<lams.size();li++){double s=0;for(size_t i=0;i<ps.size();i++)if(!dead[i]&&rej[li][i])s+=wt[i];if(s>best)best=s,bi=li;} if(bi<0)break; int legal=0;for(size_t i=0;i<ps.size();i++)if(rej[bi][i]){dead[i]=1;legal+=lab[i];} tot-=best;printf("(%d,%d,%d,%d) -> %.4e  legalrej %d\n",lams[bi][0],lams[bi][1],lams[bi][2],lams[bi][3],tot,legal);}
}
