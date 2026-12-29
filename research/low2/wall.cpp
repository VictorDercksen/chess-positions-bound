// 4x4 window with a wall square: are all placements of the men connected by quiet moves inside the window?
// types 0: queen or rook (rook moves only are used), 1 knight, 2 bishop dark, 3 bishop light. wall nmin nmax m
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){unsigned W=strtoul(v[1],0,0);int n0=atoi(v[2]),n1=atoi(v[3]),m=atoi(v[4]);int bad=0,tot=0;
 auto dk=[](int s){return (s/4+s%4)%2==0;};
 for(int n=n0;n<=n1;n++)for(int o=n;o>=0;o--)for(int k=n-o;k>=0;k--)for(int d=n-o-k;d>=0;d--){int l=n-o-k-d;if(d>m||l>m)continue;
  vector<int> t;for(int i=0;i<o;i++)t.push_back(0);for(int i=0;i<k;i++)t.push_back(1);for(int i=0;i<d;i++)t.push_back(2);for(int i=0;i<l;i++)t.push_back(3);
  size_t N=1ull<<(4*n);vector<bool> ok(N,false),seen(N,false);size_t cnt=0,first=0;bool f=false;
  // canonical: equal types in increasing order
  auto valid=[&](size_t s){unsigned u=W;int pr=-1;for(int i=0;i<n;i++){int q=s>>(4*i)&15;if(u>>q&1)return false;u|=1u<<q;if(t[i]==2&&!dk(q))return false;if(t[i]==3&&dk(q))return false;if(i&&t[i]==t[i-1]&&q<pr)return false;pr=q;}return true;};
  for(size_t s=0;s<N;s++)if(valid(s)){ok[s]=true;cnt++;if(!f){f=true;first=s;}}
  if(!cnt)continue;tot++;vector<size_t> comp;size_t left=cnt;size_t start=0;
  while(left){while(!ok[start]||seen[start])start++;vector<size_t> q{start};seen[start]=true;size_t sz=0;while(!q.empty()){size_t s=q.back();q.pop_back();sz++;unsigned u=W;int p[8];for(int i=0;i<n;i++){p[i]=s>>(4*i)&15;u|=1u<<p[i];}
    for(int i=0;i<n;i++){int x=p[i]%4,y=p[i]/4;auto go=[&](int z){int r[8];memcpy(r,p,sizeof r);r[i]=z;int a=i,b=i;while(a>0&&t[a-1]==t[i])a--;while(b+1<n&&t[b+1]==t[i])b++;sort(r+a,r+b+1);size_t e=0;for(int j=0;j<n;j++)e|=(size_t)r[j]<<(4*j);if(!seen[e]){seen[e]=true;q.push_back(e);}};
     static const int D[8][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{1,-1},{-1,1},{-1,-1}},K[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
     if(t[i]==1){for(auto&e:K){int X=x+e[0],Y=y+e[1];if(X<0||X>3||Y<0||Y>3||(u>>(4*Y+X)&1))continue;go(4*Y+X);}}
     else for(int j=t[i]==0?0:4;j<(t[i]==0?4:8);j++){int X=x+D[j][0],Y=y+D[j][1];while(X>=0&&X<4&&Y>=0&&Y<4&&!(u>>(4*Y+X)&1)){go(4*Y+X);X+=D[j][0];Y+=D[j][1];}}}}
   comp.push_back(sz);left-=sz;}
  if(comp.size()>1){bad++;size_t mx=*max_element(comp.begin(),comp.end());if(bad<=12)printf("  O%d N%d D%d L%d: %zu components, largest %.4f\n",o,k,d,l,comp.size(),(double)mx/cnt);}
 }
 printf("wall %04x men %d-%d m %d: contents %d bad %d\n",W,n0,n1,m,tot,bad);}
