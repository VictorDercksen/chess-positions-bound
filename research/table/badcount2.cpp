// Upper bound for the number of positions whose shape has more doubly flagged officers than unflagged ones (bad shapes: p+q >= n+1).
// For each pair of kings: officer sets S by (n, p+q-n), pawns ignored as blockers (they can only remove first-blocker flags). Exact in unsigned __int128.
#include "table.hpp"
typedef unsigned __int128 u;
int main(){const int O=33,Z=67;vector<u> tot(31,0);static u A[31][Z],B[31][Z];for(int X=0;X<2;X++)
 for(int km=0;km<64;km++)for(int kd=0;kd<64;kd++){int mf=km/8,mr=km%8,df=kd/8,dr=kd%8;if(max(abs(mf-df),abs(mr-dr))<=1)continue;
  auto near=[&](int f,int r){int a=abs(f-df),b=abs(r-dr);return max(a,b)==1||a*b==2;};
  memset(A,0,sizeof A);A[0][O]=1;
  auto mul=[&](const vector<array<int,3>>&g){memset(B,0,sizeof B);for(auto&t:g)for(int n=0;n+t[0]<31;n++)for(int e=0;e<Z;e++)if(A[n][e]){int q=e+t[1];if(q<0||q>=Z)continue;B[n+t[0]][q]+=A[n][e]*t[2];}memcpy(A,B,sizeof A);};
  set<int> used{km,kd};
  static const int dx[8]={1,-1,0,0,1,1,-1,-1},dy[8]={0,0,1,-1,1,-1,1,-1};
  for(int d=0;d<8;d++){map<array<int,2>,int> G;vector<int> sq,cs;for(int j=1;;j++){int f=mf+j*dx[d],r=mr+j*dy[d];if(f<0||r<0||f>7||r>7)break;used.insert(f*8+r);if(f*8+r==kd)break;sq.push_back(near(f,r));cs.push_back(((f+r)&1)==X);}
    for(int j=1;;j++){int f=mf+j*dx[d],r=mr+j*dy[d];if(f<0||r<0||f>7||r>7)break;if(f*8+r!=kd&&!count(sq.begin(),sq.end(),-9))used.insert(f*8+r);}
    // squares behind the other king on the ray: ordinary squares
    vector<int> beh;bool pk=false;for(int j=1;;j++){int f=mf+j*dx[d],r=mr+j*dy[d];if(f<0||r<0||f>7||r>7)break;if(f*8+r==kd){pk=true;continue;}if(pk)beh.push_back(((f+r)&1)==X?near(f,r):1);}
    int L=sq.size();for(int m=0;m<1<<L;m++){int n=0,e=0;bool first=true;for(int i=0;i<L;i++)if(m>>i&1){n++;e+=cs[i]?-1+(first?1:0)+sq[i]:0;first=false;}G[{n,e}]++;}
    vector<array<int,3>> g;for(auto&x:G)g.push_back({x.first[0],x.first[1],x.second});mul(g);for(int z:beh)mul({{0,0,1},{1,z-1,1}});}
  for(int s=0;s<64;s++)if(!used.count(s)){int f=s/8,r=s%8;bool kn=abs(f-mf)*abs(r-mr)==2;mul({{0,0,1},{1,((f+r)&1)==X?-1+kn+near(f,r):0,1}});}
  {u c=0;for(int e=0;e<Z;e++)c+=A[2][e];if((double)c!=62*61/2){printf("count error\n");return 1;}}
  for(int n=0;n<31;n++)for(int e=O+1;e<Z;e++)tot[n]+=A[n][e];}
 // pawn placements by (a,b,f): files independent, ranks 2..7
 static u F[9][9][9],G[9][9][9];memset(F,0,sizeof F);F[0][0][0]=1;int W1[7][7][7]={};
 for(int x=0;x<729;x++){int y=x,p=0,q=0,f=0,un=0;for(int i=0;i<6;i++){int t=y%3;y/=3;if(t==1)p++,un++;else if(t==2){q++;if(un)un--,f++;}}W1[p][q][f]++;}
 for(int k=0;k<8;k++){memset(G,0,sizeof G);for(int a=0;a<9;a++)for(int b=0;b<9;b++)for(int f=0;f<9;f++)if(F[a][b][f])for(int p=0;p<7&&a+p<9;p++)for(int q=0;q<7&&b+q<9;q++)for(int g=0;g<7&&f+g<9;g++)G[a+p][b+q][f+g]+=F[a][b][f]*W1[p][q][g];memcpy(F,G,sizeof F);}
 Tab T;double all=0;
 for(int n=0;n<=30;n++){T.build(n,0);double s=0;vector<double> N;for(int a=0;a<=8;a++)for(int b=0;b<=8;b++)for(int f=0;f<=min(a,b);f++){int cap=min(38+f-2*a-2*b-n,16-a-b);if(cap<0||!F[a][b][f])continue;T.get(a,b,cap,N);s+=(double)F[a][b][f]*N[0];}
  double t=(double)tot[n],al=3612;for(int i=0;i<n;i++)al=al*(62-i)/(i+1);all+=2*s*t;printf("n %2d bad officer sets %.4e of %.4e (%.2e)  bound for the positions, both sides: %.3e  cum %.4e\n",n,t,al,t/al,2*s*t,all);}
}
