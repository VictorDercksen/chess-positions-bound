// gc: "almost complete" families of a 4x3 window.   usage: gc maxmen < list of "o z" (obstacle mask, mask forbidden for type N')
// Types 0 Q,1 R,2 d (x+y even),3 l,4 N,5 N' (only used when z!=0).  For a multiset of men (all distinguishable) let G be the largest
// connected component of the placements graph (moves inside the window).  The multiset PASSES if
//  (H) for each of the 4 border strips X (left/right column, bottom/top row) and each placement s of a subset A of the men on X:
//      more than half of the placements of the other men on window\X give a placement in G (if no other men: s itself is in G);
//  (S) for each man and each free square allowed for it: more than half of the placements of the others, with this man there, are in G;
//  (0) G has more than half of all placements.
// Output: o z, then all triples (a,b,c), a,b<=3, a+b+c<=maxmen such that every split of c into Q,R,N(,N') passes.
#include <bits/stdc++.h>
using namespace std;static const int S=12;
int D[8][2]={{1,0},{1,1},{0,1},{-1,1},{-1,0},{-1,-1},{0,-1},{1,-1}};int KN[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
vector<int> rayl[12][8],kn[12];int pw[8];vector<int> comp_;vector<int> stk;int MAXB=3;
unsigned O_,Z_;int cl[8],m;
inline bool allowed(int t,int s){if(O_>>s&1)return false;int col=((s%4)+(s/4))&1;if(t==2)return !col;if(t==3)return col;if(t==5)return !(Z_>>s&1);return true;}
unsigned AL[6];
template<class F>void en(int i,unsigned occ,int id,F&f,int*p){if(i==m){f(id,p);return;}unsigned a=AL[cl[i]]&~occ;while(a){int s=__builtin_ctz(a);a&=a-1;p[i]=s;en(i+1,occ|1u<<s,id+s*pw[i],f,p);}}
bool passes(){int T=pw[m];fill(comp_.begin(),comp_.begin()+T,0);int nc=0;vector<int> sz(1,0);long long total=0;int p0[8];
  auto f=[&](int id,int*p){total++;if(comp_[id])return;nc++;sz.push_back(0);comp_[id]=nc;stk.clear();stk.push_back(id);int q[8];
    while(!stk.empty()){int y=stk.back();stk.pop_back();sz[nc]++;unsigned oc=O_;int z=y;for(int k=0;k<m;k++){q[k]=z%S;z/=S;oc|=1u<<q[k];}
      for(int k=0;k<m;k++){int s=q[k];
        if(cl[k]>=4){for(int t:kn[s])if(!((oc>>t)&1)&&(AL[cl[k]]>>t&1)){int w=y+(t-s)*pw[k];if(!comp_[w]){comp_[w]=nc;stk.push_back(w);}}}
        else{int st=cl[k]==0?1:2,b0=cl[k]>=2;for(int r=b0;r<8;r+=st)for(int t:rayl[s][r]){if((oc>>t)&1)break;int w=y+(t-s)*pw[k];if(!comp_[w]){comp_[w]=nc;stk.push_back(w);}}}}}};
  en(0,O_,0,f,p0);if(total==0)return true;if(nc==1)return true;
  int g=1;for(int i=1;i<=nc;i++)if(sz[i]>sz[g])g=i;if(2*(long long)sz[g]<=total)return false;static int c1[8][12],c2[8][12];memset(c1,0,sizeof c1);memset(c2,0,sizeof c2);
  unsigned X[4]={0,0,0,0};for(int y=0;y<3;y++){X[0]|=1u<<(4*y);X[1]|=1u<<(4*y+3);}for(int x=0;x<4;x++){X[2]|=1u<<x;X[3]|=1u<<(8+x);}
  static int pos[4][12];for(int j=0;j<4;j++){int k=0;for(int s=0;s<12;s++)pos[j][s]=(X[j]>>s&1)?++k:0;}
  int p5[8];p5[0]=1;for(int i=1;i<8;i++)p5[i]=p5[i-1]*5;static vector<int> A[4],B[4];for(int j=0;j<4;j++){A[j].assign(p5[m],0);B[j].assign(p5[m],0);}
  auto h=[&](int id,int*p){bool in=comp_[id]==g;for(int i=0;i<m;i++){c1[i][p[i]]++;if(in)c2[i][p[i]]++;}for(int j=0;j<4;j++){int k=0;for(int i=0;i<m;i++)k+=pos[j][p[i]]*p5[i];A[j][k]++;if(in)B[j][k]++;}};
  en(0,O_,0,h,p0);
  for(int j=0;j<4;j++)for(int k=0;k<p5[m];k++)if(A[j][k]&&2*B[j][k]<=A[j][k])return false;
  for(int i=0;i<m;i++)for(int t=0;t<12;t++)if(c1[i][t]&&2*c2[i][t]<=c1[i][t])return false;
  return true;}
int main(int c,char**v){int mx=atoi(v[1]);if(c>2)MAXB=atoi(v[2]);pw[0]=1;for(int i=1;i<8;i++)pw[i]=pw[i-1]*S;comp_.resize(pw[mx]);
 for(int s=0;s<S;s++){int x=s%4,y=s/4;for(int q=0;q<8;q++){int X=x,Y=y;while(1){X+=D[q][0];Y+=D[q][1];if(X<0||Y<0||X>=4||Y>=3)break;rayl[s][q].push_back(Y*4+X);}}for(auto&d:KN){int X=x+d[0],Y=y+d[1];if(X<0||Y<0||X>=4||Y>=3)continue;kn[s].push_back(Y*4+X);}}
 while(scanf("%u %u",&O_,&Z_)==2){for(int t=0;t<6;t++){AL[t]=0;for(int s=0;s<12;s++)if(allowed(t,s))AL[t]|=1u<<s;}
  int fr=12-__builtin_popcount(O_);map<array<int,3>,bool>R;printf("%u %u",O_,Z_);
  for(int tot=1;tot<=mx&&tot<fr;tot++)for(int a=0;a<=MAXB&&a<=tot;a++)for(int b=0;b<=MAXB&&a+b<=tot;b++){int cc=tot-a-b;bool ok=true;
    if(tot>1){if(a&&!R[{a-1,b,cc}])ok=false;if(b&&!R[{a,b-1,cc}])ok=false;if(cc&&!R[{a,b,cc-1}])ok=false;}
    for(int n1=0;ok&&n1<=(Z_?cc:0);n1++)for(int q=0;ok&&q+n1<=cc;q++)for(int r=0;ok&&n1+q+r<=cc;r++){m=0;for(int i=0;i<a;i++)cl[m++]=2;for(int i=0;i<b;i++)cl[m++]=3;for(int i=0;i<q;i++)cl[m++]=0;for(int i=0;i<r;i++)cl[m++]=1;for(int i=0;i<n1;i++)cl[m++]=5;while(m<tot)cl[m++]=4;if(!passes())ok=false;}
    R[{a,b,cc}]=ok;if(ok)printf(" %d%d%d",a,b,cc);}
  printf("\n");fflush(stdout);}}
