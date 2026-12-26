// For every obstacle mask of a 4x3 window (4 files, 3 ranks): the set of type triples (a,b,c)
// (a dark bishops, b light bishops, c others from Q,R,N; a,b<=3) such that for EVERY split of c into Q,R,N the graph of
// placements of DISTINGUISHABLE men, moves staying inside the window, is connected (one component).
// square index = y*4+x ; "dark" = (x+y) even in window coordinates.  Output: mask, list of complete triples.
#include <bits/stdc++.h>
using namespace std;
static const int S=12;
int D[8][2]={{1,0},{1,1},{0,1},{-1,1},{-1,0},{-1,-1},{0,-1},{1,-1}};int KN[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
vector<int> rayl[12][8]; vector<int> kn[12]; int mx;
static vector<char> seen; static vector<int> stk;
int pw[8];
bool conn(unsigned obs,const vector<int>&cl){int m=cl.size();int T=pw[m];
  // number of valid placements
  // count and find first by dfs
  long long total=0;int first=-1;
  function<void(int,unsigned,int)> en=[&](int i,unsigned occ,int id){if(i==m){total++;if(first<0)first=id;return;}
    for(int s=0;s<S;s++){if((occ>>s)&1)continue;int col=((s%4)+(s/4))&1;if(cl[i]==2&&col)continue;if(cl[i]==3&&!col)continue;en(i+1,occ|1u<<s,id+s*pw[i]);}};
  en(0,obs,0); if(total==0)return true;
  fill(seen.begin(),seen.begin()+T,0);stk.clear();stk.push_back(first);seen[first]=1;long long n=0;int p[8];
  while(!stk.empty()){int y=stk.back();stk.pop_back();n++;unsigned oc=obs;int z=y;for(int k=0;k<m;k++){p[k]=z%S;z/=S;oc|=1u<<p[k];}
    for(int k=0;k<m;k++){int s=p[k];
      if(cl[k]==4){for(int t:kn[s])if(!((oc>>t)&1)){int q=y+(t-s)*pw[k];if(!seen[q]){seen[q]=1;stk.push_back(q);}}}
      else {int st=cl[k]==0?1:2,b0=(cl[k]>=2)?1:0;for(int q0=b0;q0<8;q0+=st)for(int t:rayl[s][q0]){if((oc>>t)&1)break;int q=y+(t-s)*pw[k];if(!seen[q]){seen[q]=1;stk.push_back(q);}}}}}
  return n==total;}
int main(int c,char**v){mx=atoi(v[1]);int maxpop=atoi(v[2]);pw[0]=1;for(int i=1;i<8;i++)pw[i]=pw[i-1]*S;seen.resize(pw[mx]);
 for(int s=0;s<S;s++){int x=s%4,y=s/4;for(int q=0;q<8;q++){int X=x,Y=y;while(1){X+=D[q][0];Y+=D[q][1];if(X<0||Y<0||X>=4||Y>=3)break;rayl[s][q].push_back(Y*4+X);}}for(auto&d:KN){int X=x+d[0],Y=y+d[1];if(X<0||Y<0||X>=4||Y>=3)continue;kn[s].push_back(Y*4+X);}}
 auto refl=[&](unsigned m,int h,int w){unsigned r=0;for(int s=0;s<S;s++)if(m>>s&1){int x=s%4,y=s/4;if(h)x=3-x;if(w)y=2-y;r|=1u<<(y*4+x);}return r;};
 for(unsigned o=0;o<4096;o++){if(__builtin_popcount(o)>maxpop)continue;
   // canonical under reflections (vertical reflection keeps colours as 2 rows shift: y->2-y keeps parity; horizontal flips)
   bool can=true;for(int h=0;h<2;h++)for(int w=0;w<2;w++)if(refl(o,h,w)<o)can=false; if(!can)continue;
   int sq=12-__builtin_popcount(o); map<array<int,3>,bool> R;
   printf("%u",o);
   for(int tot=1;tot<=mx&&tot<sq;tot++)for(int a=0;a<=3&&a<=tot;a++)for(int b=0;b<=3&&a+b<=tot;b++){int cc=tot-a-b;
      bool ok=true; // need all sub-triples complete (monotone closure)
      if(a&&!R[{a-1,b,cc}]&&tot>1)ok=false; if(b&&!R[{a,b-1,cc}]&&tot>1)ok=false; if(cc&&!R[{a,b,cc-1}]&&tot>1)ok=false;
      for(int q=0;ok&&q<=cc;q++)for(int r=0;ok&&q+r<=cc;r++){vector<int>cl;for(int i=0;i<a;i++)cl.push_back(2);for(int i=0;i<b;i++)cl.push_back(3);for(int i=0;i<q;i++)cl.push_back(0);for(int i=0;i<r;i++)cl.push_back(1);for(int i=0;i<cc-q-r;i++)cl.push_back(4);if(!conn(o,cl))ok=false;}
      R[{a,b,cc}]=ok; if(ok)printf(" %d%d%d",a,b,cc);}
   printf("\n");fflush(stdout);}
}
