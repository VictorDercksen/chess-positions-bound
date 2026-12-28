// Exact number of letterings with real colours, for the tuples with cap <= n - 14 + 2, ALL class vectors, all splits of the free men, both relations of the kings' colours. Exact integers (u64 tables, u128 sums).
// output: n a b cap grp td max(N/w)   ; colours relative to the own king: o0, g = king's colour, o1, h = the other
#include <bits/stdc++.h>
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
int main(int ac,char**av){int DL=2,N0=18,N1=26;int only=ac>1?atoi(av[1]):-1;
 for(int i=0;i<40;i++){C_[i][0]=1;for(int j=1;j<=i;j++)C_[i][j]=C_[i-1][j-1]+(j<i?C_[i-1][j]:0);}
 memset(id,-1,sizeof id);for(int a=0;a<5;a++)for(int b=0;a+b<5;b++)for(int g=0;g<5;g++)for(int h=0;h<9;h++){id[a][b][g][h]=L.size();L.push_back({a,b,g,h});}
 V one;memset(&one,0,sizeof one);for(int c=0;c<2;c++)for(int q=0;q<2;q++)for(int r=0;r<3;r++)for(int n=0;n<3;n++)for(int d=0;d<2;d++)for(int l=0;l<2;l++)one.v[c][q][r][n][d][l][0]=1;
 for(size_t q=0;q<L.size();q++){auto&l=L[q];V U=one,W;for(int i=0;i<l.o0;i++){step(W,U,1,1);U=W;}for(int i=0;i<l.o1;i++){step(W,U,1,0);U=W;}for(int i=0;i<l.g;i++){step(W,U,2,1);U=W;}for(int i=0;i<l.h;i++){step(W,U,3,0);U=W;}
  V A=U;for(int x0=0;x0+l.s()<=15;x0++){V B=A;for(int x1=0;x0+x1+l.s()<=15;x1++){u64 s=0;for(int e=0;e<9;e++){s+=B.v[1][0][0][0][0][0][e];WM[q][x0][x1][e]=s;WD[q][x0][x1][e]=B.v[0][0][0][0][0][0][e];}step(W,B,0,0);B=W;}step(W,A,0,1);A=W;}}
 auto lift=[&](const u64 (*T)[16][16][9]){vector<TB> R(L.size());for(size_t q=0;q<L.size();q++){auto&l=L[q];TB&t=R[q];t.n0=l.o0+l.g+1;t.n1=l.o1+l.h+1;t.z.assign((size_t)t.n0*t.n1*256*9,0);
   for(int a=0;a<=l.o0;a++)for(int b=0;b<=l.o1;b++)for(int g=0;g<=l.g;g++)for(int h=0;h<=l.h;h++){u64 c=C_[l.o0][a]*C_[l.o1][b]*C_[l.g][g]*C_[l.h][h];int q2=id[a][b][g][h],s=a+b+g+h;
     for(int x0=0;x0+s<=15;x0++)for(int x1=0;x0+x1+s<=15;x1++){u64*o=t.at(l.o0-a+l.g-g,l.o1-b+l.h-h,x0,x1);for(int e=0;e<9;e++)o[e]+=c*T[q2][x0][x1][e];}}}return R;};
 auto PM=lift(WM),PD=lift(WD);
 struct T{int n,a,b,cap;ld mx[3][6];};vector<vector<T>> tp(27);for(int n=N0;n<=N1;n++)for(int a=0;a<=8;a++)for(int b=0;b<=8;b++){if(n+a+b>30)continue;set<int> cs;for(int f=0;f<=min(a,b);f++){int c=min(38+f-2*a-2*b-n,16-a-b);if(c>=n-14&&c<=n-14+DL)cs.insert(c);}for(int c:cs){T t{n,a,b,c,{}};tp[n].push_back(t);}}
 vector<vector<int>> by(17);for(size_t q=0;q<L.size();q++)by[min(16,L[q].s())].push_back(q); // sizes up to 16
 long digits=0;static u64 X[9][13][16][16][3];
 for(int mp=2;mp<=26;mp++){if(only>=0&&mp!=only)continue;for(size_t jq=0;jq<L.size();jq++){auto&j=L[jq];int F=mp-j.s();if(F<0)continue;ld wj=powl(.75L,j.o0+j.o1+j.g)*powl(.875L,j.h);
   for(int same=0;same<2;same++)for(int F0=0;F0<=F;F0++){int F1=F-F0;TB&pd=PD[jq];
     // X[b0][b1][x0][x1][u], u: excess of D = (number of D) - 7 + u
     memset(X,0,sizeof X);for(int a0=0;a0<pd.n0;a0++)for(int a1=0;a1<pd.n1;a1++){int A0=same?a0:a1,A1=same?a1:a0;/* colours relative to D's king */
       for(int f0=0;f0<=F0;f0++)for(int f1=0;f1<=F1;f1++){int x0=f0+A0,x1=f1+A1;if(x0+x1>15)continue;u64 c=C_[F0][f0]*C_[F1][f1];int y0=F0-f0,y1=F1-f1;
         for(int b0=0;b0<9;b0++)for(int b1=0;b1<13;b1++){int Y0=y0+b0,Y1=y1+b1,nd=mp-x0-x1+b0+b1;if(nd>15)break;const u64*p=same?pd.at(a0,a1,Y0,Y1):pd.at(a0,a1,Y1,Y0);for(int u=0;u<3;u++){int e=nd-7+u;if(e>=0&&e<=8)X[b0][b1][x0][x1][u]+=c*p[e];}}}}
     for(int n=max(N0,mp);n<=N1&&n-mp<=16;n++)for(int iq:by[n-mp]){auto&i=L[iq];TB&pm=PM[iq];u128 S[16][3][3];memset(S,0,sizeof S);digits++;
       for(int b0=0;b0<pm.n0;b0++)for(int b1=0;b1<pm.n1;b1++){int I=i.s()-b0-b1;for(int k=max(I,n-15);k<=15;k++){int x=k-I;if(x>mp)break;for(int x0=0;x0<=x;x0++){const u64*t=X[b0][b1][x0][x-x0];if(!(t[0]|t[1]|t[2]))continue;const u64*p=pm.at(b0,b1,x0,x-x0);
          for(int v=0;v<3;v++){int E=min(8,k-7+v);if(E<0)continue;u64 w=p[E];if(w)for(int u=0;u+v<3;u++)S[k][u][v]+=(u128)w*t[u];}}}}
       for(auto&t:tp[n]){int A=8-t.a,M=8-t.b,d=t.cap-(n-14);u128 N=0;for(int k=max(0,n-15);k<=15;k++){if(k-7>A)continue;for(int u=0;u<=d;u++){int e=n-k-7+u;if(e<0||e>M||e>t.cap)continue;int v=min(d-u,A-(k-7));N+=S[k][u][v];}}
         if(!N)continue;for(int td=0;td<6;td++)if(okt(i,td)){ld r=(ld)N/(wj*powl(WL[td]/1000.L,i.o0+i.o1+i.g)*powl(WH[td]/1000.L,i.h));for(int g=0;g<3;g++)if(okt(j,g==0?0:g==1?2:5)&&r>t.mx[g][td])t.mx[g][td]=r;}}}}}
  fprintf(stderr,"mp %d digits %ld\n",mp,digits);}
 for(int n=N0;n<=N1;n++)for(auto&t:tp[n])for(int g=0;g<3;g++)for(int td=0;td<6;td++)printf("%d %d %d %d %d %d %.18Lg\n",n,t.a,t.b,t.cap,g,td,t.mx[g][td]);}
