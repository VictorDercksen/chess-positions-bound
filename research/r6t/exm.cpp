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
  V A=U;for(int x0=0;x0+l.s()<=15;x0++){V B=A;for(int x1=0;x0+x1+l.s()<=15;x1++){for(int e=0;e<9;e++)WM[q][x0][x1][e]=0;for(auto&T:tys){P p=mark(B,T.k);u64 s=0;for(int e=0;e<9;e++){s+=p[e];u64 y=(s*4000+T.r-1)/T.r;if(y>WM[q][x0][x1][e])WM[q][x0][x1][e]=y;}}for(int e=0;e<9;e++){WD[q][x0][x1][e]=B.v[0][0][0][0][0][0][e];}step(W,B,0,0);B=W;}step(W,A,0,1);A=W;}}
 auto lift=[&](const u64 (*T)[16][16][9]){vector<TB> R(L.size());for(size_t q=0;q<L.size();q++){auto&l=L[q];TB&t=R[q];t.n0=l.o0+l.g+1;t.n1=l.o1+l.h+1;t.z.assign((size_t)t.n0*t.n1*256*9,0);
   for(int a=0;a<=l.o0;a++)for(int b=0;b<=l.o1;b++)for(int g=0;g<=l.g;g++)for(int h=0;h<=l.h;h++){u64 c=C_[l.o0][a]*C_[l.o1][b]*C_[l.g][g]*C_[l.h][h];int q2=id[a][b][g][h],s=a+b+g+h;
     for(int x0=0;x0+s<=15;x0++)for(int x1=0;x0+x1+s<=15;x1++){u64*o=t.at(l.o0-a+l.g-g,l.o1-b+l.h-h,x0,x1);for(int e=0;e<9;e++)o[e]+=c*T[q2][x0][x1][e];}}}return R;};
 auto PM=lift(WM),PD=lift(WD);
 struct T{int n,a,b,cap;ld mx[3][6];};vector<vector<T>> tp(27);for(int n=N0;n<=N1;n++)for(int a=0;a<=8;a++)for(int b=0;b<=8;b++){if(n+a+b>30)continue;set<int> cs;for(int f=0;f<=min(a,b);f++){int c=min(38+f-2*a-2*b-n,16-a-b);if(c>=n-14&&c<=n-14+DL)cs.insert(c);}for(int c:cs){T t{n,a,b,c,{}};tp[n].push_back(t);}}

 // floating point pass: all terms are >= 0, relative error below 1e-11
 static int off[17];for(int x=0;x<16;x++)off[x+1]=off[x]+x+1;const int NP=136; // pairs (x0,x1) by total x, x0
 static double *H=(double*)aligned_alloc(64,136*3*144*8),*H2=(double*)aligned_alloc(64,136*3*144*8);auto at=[&](double*h,int b,int u)->double*{return h+((size_t)b*3+u)*144;};
 struct R{int q,s;struct B{int bi,I;vector<double> p;};vector<B> b;double iw[6];bool ok[6];};vector<R> rows;for(size_t q=0;q<L.size();q++){auto&i=L[q];if(i.s()>16)continue;R r;r.q=q;r.s=i.s();TB&pm=PM[q];
   for(int b0=0;b0<pm.n0;b0++)for(int b1=0;b1<pm.n1;b1++){if(b0+b1>15)continue;R::B z;z.bi=off[b0+b1]+b0;z.I=r.s-b0-b1;z.p.assign(3*16*16,0);z.I+=MU;for(int k=z.I;k<16;k++)for(int v=0;v<3;v++){int E=min(8,k-7+v);if(E<0)continue;for(int x0=0;x0<=k-z.I;x0++)z.p[(v*16+k)*16+x0]=(double)pm.at(b0,b1,x0,k-z.I-x0)[E];}r.b.push_back(z);}
   for(int d=0;d<6;d++){r.ok[d]=okt(i,d);r.iw[d]=1/(pow(49/64.,i.o0+i.o1+i.g)*pow(.875,i.h));}rows.push_back(r);}
 vector<vector<int>> by(17);for(size_t q=0;q<rows.size();q++)by[rows[q].s].push_back(q);
 long digits=0;auto T0=chrono::steady_clock::now();
 for(size_t jq=0;jq<L.size();jq++){auto&j=L[jq];if(j.s()>26)continue;double wj=1/(pow(.75,j.o0+j.o1+j.g)*pow(.875,j.h));bool oj[3]={okt(j,0),okt(j,2),okt(j,5)};
  for(int same=0;same<2;same++){vector<double> base(136*3*144,0.);TB&pd=PD[jq];
   for(int a0=0;a0<pd.n0;a0++)for(int a1=0;a1<pd.n1;a1++){int A0=same?a0:a1,A1=same?a1:a0;if(A0+A1>15)continue;for(int b0=0;b0<16;b0++)for(int b1=0;b0+b1<16;b1++){const u64*p=same?pd.at(a0,a1,b0,b1):pd.at(a0,a1,b1,b0);int nd=j.s()-A0-A1+b0+b1;if(nd>15)continue;for(int u=0;u<3;u++){int e=nd-7+u;if(e>=0&&e<=8)at(base.data(),off[b0+b1]+b0,u)[off[A0+A1]+A0]+=(double)p[e];}}}
   int Fm=26-j.s();vector<double> f1=base; // F0=0, F1 grows
   auto grow=[&](const double*h,double*g,int col){memset(g,0,136*3*144*8);for(int b=0;b<16;b++)for(int b0=0;b0<=b;b0++){int bi=off[b]+b0,b2=b<15?off[b+1]+(col==0?b0+1:b0):-1;for(int u=0;u<3;u++){double*o=g+((size_t)bi*3+u)*144;if(b2>=0){const double*p=h+((size_t)b2*3+u)*144;for(int z=0;z<136;z++)o[z]=p[z];}
       const double*p=h+((size_t)bi*3+u)*144;for(int x=1;x<16;x++)for(int x0=0;x0<=x;x0++){if(col==0){if(x0>0)o[off[x]+x0]+=p[off[x-1]+x0-1];}else if(x0<x)o[off[x]+x0]+=p[off[x-1]+x0];}}}};
   for(int F1=0;F1<=Fm;F1++){memcpy(H,f1.data(),136*3*144*8);for(int F0=0;F0+F1<=Fm;F0++){int mp=j.s()+F0+F1;
     for(int n=max(N0,mp+MU);n<=N1&&n-mp-MU<=16;n++)for(int ri:by[n-mp-MU]){auto&r=rows[ri];double S[16][3][3];memset(S,0,sizeof S);digits++;
       for(auto&z:r.b){const double*h0=H+(size_t)z.bi*3*144;for(int k=max(z.I,n-15);k<16;k++){int x=k-z.I;if(x>mp)break;int o=off[x];__mmask16 m=(1u<<(x+1))-1;__m512d ha[3],hb[3];for(int u=0;u<3;u++){ha[u]=_mm512_maskz_loadu_pd((__mmask8)m,h0+u*144+o);hb[u]=_mm512_maskz_loadu_pd((__mmask8)(m>>8),h0+u*144+o+8);}
          for(int v=0;v<3;v++){const double*p=&z.p[(v*16+k)*16];__m512d pa=_mm512_loadu_pd(p),pb=_mm512_loadu_pd(p+8);for(int u=0;u+v<3;u++)S[k][u][v]+=_mm512_reduce_add_pd(_mm512_fmadd_pd(pa,ha[u],_mm512_mul_pd(pb,hb[u])));}}}
       for(auto&t:tp[n]){int A=8-t.a,M=8-t.b,d=t.cap-(n-14);double N=0;for(int k=max(0,n-15);k<=15;k++){if(k-7>A)continue;for(int u=0;u<=d;u++){int e=n-k-7+u;if(e<0||e>M||e>t.cap)continue;int v=min(d-u,A-(k-7));N+=S[k][u][v];}}
         if(N==0)continue;for(int td=0;td<6;td++)if(r.ok[td]){double q=N*wj*r.iw[td];for(int g=0;g<3;g++)if(oj[g]&&q>t.mx[g][td])t.mx[g][td]=q;}}}
     if(F0+F1<Fm){grow(H,H2,0);swap(H,H2);}}
    if(F1<Fm){vector<double> g(f1.size());grow(f1.data(),g.data(),1);f1.swap(g);}}}
  if(jq%25==0)fprintf(stderr,"j %zu digits %ld t %.0f\n",jq,digits,chrono::duration<double>(chrono::steady_clock::now()-T0).count());}
 for(int n=N0;n<=N1;n++)for(auto&t:tp[n])for(int g=0;g<3;g++)for(int td=0;td<6;td++)printf("%d %d %d %d %d %d %.18Lg\n",n,t.a,t.b,t.cap,g,td,t.mx[g][td]);}
