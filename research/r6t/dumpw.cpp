// Exact number of letterings with real colours, for the tuples with cap <= n - 14 + 2, ALL class vectors, all splits of the free men, both relations of the kings' colours. Exact integers (u64 tables, u128 sums).
// output: n a b cap grp td max(N/w)   ; colours relative to the own king: o0, g = king's colour, o1, h = the other
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128; typedef long double ld;
typedef array<u64,17> P; struct V{P v[2][2][3][3][2][2];};
static bool hit(int f,int k){return (f==1&&(k==2||k==3))||(f==2&&(k==1||k==3))||(f==3&&k==0);}
static void step(V&W,const V&U,int f,int c0){memset(&W,0,sizeof W);for(int c=0;c<2;c++)for(int q=0;q<2;q++)for(int r=0;r<3;r++)for(int n=0;n<3;n++)for(int d=0;d<2;d++)for(int l=0;l<2;l++){P&w=W.v[c][q][r][n][d][l];
  for(int k=0;k<4;k++){int c2=c-hit(f,k);if(c2<0)continue;int q2=q,r2=r,n2=n,d2=d,l2=l,s=0;if(k==0){if(n<2)n2++;else s=1;}else if(k==1){int&x=c0?d2:l2;if(x<1)x++;else s=1;}else if(k==2){if(r<2)r2++;else s=1;}else{if(q<1)q2++;else s=1;}
   const P&b=U.v[c2][q2][r2][n2][d2][l2];for(int i=0;i+s<17;i++)w[i+s]+=b[i];}}}
struct I4{int o0,o1,g,h;int s()const{return o0+o1+g+h;}};static vector<I4> L;static int id[5][5][5][9];
static u64 WM[675][16][16][9],WD[675][16][16][9];static u64 C_[40][40];
static const int TO[6]={2,3,3,4,4,4},TG[6]={1,2,2,4,4,4},TH[6]={2,3,4,4,6,8};static const int WL[6]={920,905,890,875,860,860},WH[6]={960,945,945,930,923,930};
static bool okt(const I4&v,int t){return v.o0+v.o1<=TO[t]&&v.g<=TG[t]&&v.h<=TH[t];}
struct TB{vector<u64> z;int n0,n1;u64*at(int b0,int b1,int x0,int x1){return &z[(((size_t)b0*n1+b1)*256+x0*16+x1)*9];}};
static void addp(P&a,const P&b,int s){for(int i=0;i+s<17;i++)a[i+s]+=b[i];}
static P mark(const V&U,const vector<vector<int>>&ks){P res{};function<void(int,int,int,int,int,int)> go=[&](int i,int q,int r,int n,int d,int s){if(i==(int)ks.size()){addp(res,U.v[0][q][r][n][d][0],s);return;}for(int k:ks[i]){int q2=q,r2=r,n2=n,d2=d,s2=s;if(k==0){if(n<2)n2++;else s2++;}if(k==1){if(d<1)d2++;else s2++;}if(k==2){if(r<2)r2++;else s2++;}if(k==3){if(q<1)q2++;else s2++;}go(i+1,q2,r2,n2,d2,s2);}};go(0,0,0,0,0,0);return res;}
int main(int ac,char**av){int MU=atoi(getenv("MU"));struct Ty{vector<vector<int>> k;int r;};vector<Ty> tys;if(MU==2)tys={{{{2,3},{0}},100},{{{1,3},{0}},103},{{{2,3},{1}},122},{{{1,3},{2}},101},{{{2,3},{2,3}},182},{{{2,3},{1,3}},182},{{{1,3},{1,3}},186}};else tys={{{{2,3}},4000}};int DL=2,N0=18,N1=26;int only=ac>1?atoi(av[1]):-1;
 for(int i=0;i<40;i++){C_[i][0]=1;for(int j=1;j<=i;j++)C_[i][j]=C_[i-1][j-1]+(j<i?C_[i-1][j]:0);}
 memset(id,-1,sizeof id);for(int a=0;a<5;a++)for(int b=0;a+b<5;b++)for(int g=0;g<5;g++)for(int h=0;h<9;h++){id[a][b][g][h]=L.size();L.push_back({a,b,g,h});}
 V one;memset(&one,0,sizeof one);for(int c=0;c<2;c++)for(int q=0;q<2;q++)for(int r=0;r<3;r++)for(int n=0;n<3;n++)for(int d=0;d<2;d++)for(int l=0;l<2;l++)one.v[c][q][r][n][d][l][0]=1;
 for(size_t q=0;q<L.size();q++){auto&l=L[q];V U=one,W;for(int i=0;i<l.o0;i++){step(W,U,1,1);U=W;}for(int i=0;i<l.o1;i++){step(W,U,1,0);U=W;}for(int i=0;i<l.g;i++){step(W,U,2,1);U=W;}for(int i=0;i<l.h;i++){step(W,U,3,0);U=W;}
  V A=U;for(int x0=0;x0+l.s()<=15;x0++){V B=A;for(int x1=0;x0+x1+l.s()<=15;x1++){for(int e=0;e<9;e++)WM[q][x0][x1][e]=0;if(MU==0){u64 s=0;for(int e=0;e<9;e++){s+=B.v[1][0][0][0][0][0][e];WM[q][x0][x1][e]=s;}}else for(auto&T:tys){P p=mark(B,T.k);u64 s=0;for(int e=0;e<9;e++){s+=p[e];u64 y=(s*4000+T.r-1)/T.r;if(y>WM[q][x0][x1][e])WM[q][x0][x1][e]=y;}}for(int e=0;e<9;e++){WD[q][x0][x1][e]=B.v[0][0][0][0][0][0][e];}step(W,B,0,0);B=W;}step(W,A,0,1);A=W;}}
 for(int t=0;t<1;t++){string nm=string("wm_")+getenv("MU")+".txt";FILE*o=fopen(nm.c_str(),"w");for(size_t q=0;q<L.size();q++){auto&l=L[q];for(int x0=0;x0+l.s()<=15;x0++)for(int x1=0;x0+x1+l.s()<=15;x1++){u64*w=WM[q][x0][x1];if(!w[8])continue;fprintf(o,"%d %d %d %d %d %d",l.o0,l.o1,l.g,l.h,x0,x1);for(int e=0;e<9;e++)fprintf(o," %llu",w[e]);fprintf(o,"\n");}}fclose(o);}
}
