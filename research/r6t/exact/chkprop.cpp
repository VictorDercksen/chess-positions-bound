// Complete check of TableS1, TableS2 through the class bound TT, exact integers. Data from the Lean files (data.txt).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128; typedef long double ld;
static u64 wf[16][225][9]; static u128 cT[2][31][9][9][9]; static u64 fc[2][3][6][31];
static u64 cm[4][17][225][9]; // 0: S1, 1: two marks (times 1000/rT), 2: pawn + one mark
static u64 C_[40][40];
// letters of one side: value for states c,q,r,n,d,l ; polynomials in number of promoted men
typedef array<u64,17> P; struct V{P v[2][2][3][3][2][2];};
static bool hit(int f,int k){return (f==1&&(k==2||k==3))||(f==2&&(k==1||k==3))||(f==3&&k==0);} // f 0 n,1 o,2 g,3 h ; k 0 N 1 B 2 R 3 Q
static void addp(P&a,const P&b,int s){for(int i=0;i+s<17;i++)a[i+s]+=b[i];}
static void step(V&W,const V&U,int f,int dark){memset(&W,0,sizeof W);
 for(int c=0;c<2;c++)for(int q=0;q<2;q++)for(int r=0;r<3;r++)for(int n=0;n<3;n++)for(int d=0;d<2;d++)for(int l=0;l<2;l++){P&w=W.v[c][q][r][n][d][l];
  for(int k=0;k<4;k++){int c2=c-hit(f,k);if(c2<0)continue;int q2=q,r2=r,n2=n,d2=d,l2=l,s=0;
   if(k==0){if(n<2)n2++;else s=1;}else if(k==1){int&x=dark?d2:l2;if(x<1)x++;else s=1;}else if(k==2){if(r<2)r2++;else s=1;}else{if(q<1)q2++;else s=1;}
   addp(w,U.v[c2][q2][r2][n2][d2][l2],s);}}}
static u64 cum(const P&p,int E){u64 s=0;for(int i=0;i<=E;i++)s+=p[i];return s;}
static P mark(const V&U,vector<vector<int>> ks){ // no attackers; letters: marks in order, bishop marks on dark squares
 P res{};int q=0,r=0,n=0,d=0;function<void(int,int,int,int,int,int)> go=[&](int i,int q,int r,int n,int d,int s){
  if(i==(int)ks.size()){addp(res,U.v[0][q][r][n][d][0],s);return;}
  for(int k:ks[i]){int q2=q,r2=r,n2=n,d2=d,s2=s;if(k==0){if(n<2)n2++;else s2++;}if(k==1){if(d<1)d2++;else s2++;}if(k==2){if(r<2)r2++;else s2++;}if(k==3){if(q<1)q2++;else s2++;}go(i+1,q2,r2,n2,d2,s2);}};
 go(0,q,r,n,d,0);return res;}
struct Ty{const char*nm;vector<vector<int>> k;int r;};
static vector<Ty> tys={{"kO",{{2,3},{0}},100},{"kD",{{1,3},{0}},103},{"bO",{{2,3},{1}},122},{"rD",{{1,3},{2}},101},
 {"prOr",{{2,3},{2,3}},182},{"prOb",{{2,3},{1,3}},182},{"prOn",{{2,3},{0}},182},{"prDr",{{1,3},{2,3}},186},{"prDb",{{1,3},{1,3}},186},{"prDn",{{1,3},{0}},186},{"ep",{{2,3},{1,3}},182}};
static int tri(int v,int i){return i==0?v/45:i==1?v/9%5:v%9;} static int sz(int v){return v/45+v/9%5+v%9;}
static const int TO[6]={2,3,3,4,4,4},TG[6]={1,2,2,4,4,4},TH[6]={2,3,4,4,6,8};
static const int WL[6]={920,905,890,875,860,860},WH[6]={960,945,945,930,923,930};
static bool okv(int v,int t){return tri(v,0)<=TO[t]&&tri(v,1)<=TG[t]&&tri(v,2)<=TH[t];}
// big numbers for exact comparison
typedef vector<unsigned> Bg; static Bg mk(u128 x){Bg r;while(x){r.push_back((unsigned)x);x>>=32;}return r;}
static void ml(Bg&a,unsigned y){u64 c=0;for(auto&d:a){c+=(u64)d*y;d=(unsigned)c;c>>=32;}if(c)a.push_back((unsigned)c);} static void ml64(Bg&a,u64 y){Bg h=a;ml(a,(unsigned)y);if(y>>32){ml(h,(unsigned)(y>>32));h.insert(h.begin(),0);if(h.size()<a.size())h.resize(a.size());a.resize(h.size());u64 c=0;for(size_t i=0;i<h.size();i++){c+=(u64)h[i]+a[i];a[i]=(unsigned)c;c>>=32;}if(c)a.push_back((unsigned)c);}}
static bool le(Bg a,Bg b){while(a.size()&&!a.back())a.pop_back();while(b.size()&&!b.back())b.pop_back();if(a.size()!=b.size())return a.size()<b.size();for(int i=a.size()-1;i>=0;i--)if(a[i]!=b[i])return a[i]<b[i];return true;}
int main(int ac,char**av){string TE=av[1],TI=av[2];int DE=atoi(av[3]),DI=atoi(av[4]);FILE*f=fopen("../data.txt","r");auto rd=[&]{u64 x;if(fscanf(f,"%llu",&x)!=1)abort();return x;};auto rdb=[&]{char h[64];if(fscanf(f,"%63s",h)!=1)abort();u128 x=0;for(char*p=h;*p;p++)x=x*10+(*p-'0');return x;};
 for(auto&x:wf)for(auto&y:x)for(auto&z:y)z=rd();
 for(int m=0;m<2;m++)for(int n=0;n<27;n++)for(auto&y:cT[m][n])for(auto&z:y)for(auto&w:z)w=rdb();
 for(int m=0;m<2;m++)for(int g=0;g<3;g++)for(int d=0;d<6;d++)for(int n=0;n<27;n++)fc[m][g][d][n]=rd();
 memset(cT,0,sizeof cT);memset(fc,0,sizeof fc);for(int m=0;m<2;m++){string t=m?TI:TE;map<array<int,4>,u128> z;{ifstream g(t+".tgt");int q,n,a,b,c;string v;while(g>>q>>n>>a>>b>>c>>v){u128 x=0;for(char h:v)x=x*10+(h-'0');z[{n,a,b,c}]=x;}}
  for(int n=0;n<27;n++)for(int a=0;a<9;a++)for(int b=0;b<9;b++)for(int ff=0;ff<=min(a,b);ff++){if(n+a+b>30)continue;int c=min(38+ff-2*a-2*b-n,16-a-b);if(c>=0&&z.count({n,a,b,c}))cT[m][n][a][b][ff]=z[{n,a,b,c}];}
  ifstream g(t+".fac");int q,gr,d,n;u64 v;while(g>>q>>gr>>d>>n>>v){fc[0][gr][d][n]=v;fc[1][gr][d][n]=1;}}
 for(int i=0;i<40;i++){C_[i][0]=1;for(int j=1;j<=i;j++)C_[i][j]=C_[i-1][j-1]+(j<i?C_[i-1][j]:0);}
 // side tables
 static V st[5][5][5][9]; V one;memset(&one,0,sizeof one);for(int c=0;c<2;c++)for(int q=0;q<2;q++)for(int r=0;r<3;r++)for(int n=0;n<3;n++)for(int d=0;d<2;d++)for(int l=0;l<2;l++)one.v[c][q][r][n][d][l][0]=1;
 map<string,int> dom;
 for(int od=0;od<5;od++)for(int ol=0;od+ol<5;ol++)for(int g=0;g<5;g++)for(int h=0;h<9;h++){V U=one,W;for(int i=0;i<od;i++){step(W,U,1,1);U=W;}for(int i=0;i<ol;i++){step(W,U,1,0);U=W;}for(int i=0;i<g;i++){step(W,U,2,1);U=W;}for(int i=0;i<h;i++){step(W,U,3,0);U=W;}
  int k=45*(od+ol)+9*g+h,s=sz(k);V A=U;for(int fd=0;fd+s<=15;fd++){V B=A;for(int fl=0;fd+fl+s<=15;fl++){int F=fd+fl;
   for(int E=0;E<9;E++){auto up=[&](int t,u64 x){cm[t][F][k][E]=max(cm[t][F][k][E],x);};up(0,cum(B.v[1][0][0][0][0][0],E));
    up(2,cum(mark(B,{{2,3}}),E));}
   if(F+s<=14)for(auto&T:tys){P p=mark(B,T.k);for(int E=0;E<9;E++){if(string(T.nm)=="bO"){cm[3][F][k][E]=max(cm[3][F][k][E],cum(p,E));continue;}u64 x=cum(p,E)*4000,y=(x+T.r-1)/T.r;if(y>cm[1][F][k][E])cm[1][F][k][E]=y;}}
   if(fd+fl+1+s<=15){step(W,B,0,0);B=W;}}
   if(fd+1+s<=15){step(W,A,0,1);A=W;}}}
 // sizes, monotone, P3
 for(int t=0;t<4;t++){u64 mx=0;long p3=0,raised=0;for(int F=0;F<16;F++)for(int k=0;k<225;k++)for(int E=0;E<9;E++){mx=max(mx,cm[t][F][k][E]);if(E&&cm[t][F][k][E]<cm[t][F][k][E-1])puts("not monotone");}
  for(int k=224;k>=0;k--)for(int F=0;F<16;F++)for(int E=0;E<9;E++)for(int x=0;x<3;x++){int k2=k+(x==0?45:x==1?9:1);if(tri(k,x)>=(x==2?8:4))continue;u64 a=cm[t][F][k2][E];if(a>cm[t][F+1][k][E]){p3++;cm[t][F+1][k][E]=a;raised++;}}
  printf("table %d: largest %llu (2^%.2f), P3 violated %ld\n",t,mx,log2((double)mx),p3);}
 {FILE*o=fopen("/dev/null","w");for(int t=0;t<4;t++)for(int k=0;k<225;k++){for(int E=0;E<9;E++)for(int F=0;F<16;F++)fprintf(o,"%llu ",cm[t][F][k][E]);fprintf(o,"\n");}fclose(o);}
 // main check
 for(int t=0;t<4;t++){int mk_=t==0?0:t==2?1:2;const ld RR=t==0?1:t==1?40:t==2?7.4L:1.22L;const auto&fac=fc[t?1:0];
  static u64 PM[225][17][16][9];memset(PM,0,sizeof PM);
  for(int i=0;i<225;i++){int o=tri(i,0),g=tri(i,1),h=tri(i,2);for(int x=0;x<=o;x++)for(int y=0;y<=g;y++)for(int z=0;z<=h;z++){u64 w=C_[o][x]*C_[g][y]*C_[h][z];int s=o+g+h-x-y-z;for(int F=0;F<16;F++)for(int E=0;E<9;E++)PM[i][s][F][E]+=w*cm[t][F][45*x+9*y+z][E];}}
  ld worst[31]={},wall=0;long cnt=0,bad=0,close=0;map<array<int,3>,ld> fw;map<int,ld> need; // need: n -> largest ratio
  static u64 XV[225][16][17][9];
  for(int m=0;m+mk_<=30;m++){
   memset(XV,0,sizeof XV);
   for(int j=0;j<225;j++){int F0=m-sz(j);if(F0<0)continue;int o=tri(j,0),g=tri(j,1),h=tri(j,2);
    for(int x=0;x<=o;x++)for(int y=0;y<=g;y++)for(int z=0;z<=h;z++){u64 w=C_[o][x]*C_[g][y]*C_[h][z];int r=o+g+h-x-y-z,k=45*x+9*y+z;
     for(int F=r;F<16&&F-r<=F0;F++)for(int s=0;s<17;s++){int fd=s+F0-(F-r);if(fd>15)continue;u64 b=w*C_[F0][F-r];for(int e=0;e<9;e++)XV[j][F][s][e]+=b*wf[fd][k][e];}}}
   for(int i=0;i<225;i++){int n=m+sz(i)+mk_;if(n>26)continue; // beyond 26 shown to be zero below
    int si=sz(i);
    for(int j=0;j<225;j++)if(sz(j)<=m){u128 T[9][9];memset(T,0,sizeof T);bool any=false;
      for(int s=0;s<=si;s++)for(int F=0;F<16;F++){const u64*p=PM[i][s][F],*x=XV[j][F][s];if(!p[8])continue;for(int e=0;e<9;e++)if(x[e]){any=true;for(int E=0;E<9;E++)T[E][e]+=(u128)p[E]*x[e];}}
      if(!any)continue;
      ld wj=powl(.75L,tri(j,0)+tri(j,1))*powl(.875L,tri(j,2));
      for(int a=0;a<9;a++)for(int b=0;b<9;b++)if(n+a+b<=30)for(int ff=0;ff<=min(a,b);ff++){int C=38+ff-2*a-2*b-n;if(C<0)continue;int M=min(8-b,C);u128 v=0;for(int e=0;e<=M;e++)v+=T[min(8-a,C-e)][e];if(!v)continue;
        for(int td=0;td<6;td++)if(okv(i,td)){int DD=td<3?DE:DI;if(t==0&&n>=18&&min(C,16-a-b)<=n-14+DD)continue;u128 c=cT[td<3?0:1][n][a][b][ff];ld wi=t==0?powl(WL[td]/1000.0L,tri(i,0)+tri(i,1))*powl(WH[td]/1000.0L,tri(i,2)):powl(49/64.0L,tri(i,0)+tri(i,1))*powl(.875L,tri(i,2));
         for(int g=0;g<3;g++){int tm=g==0?0:g==1?2:5;if(!okv(j,tm))continue; // limits of type 1 lie in those of 2, of 3 and 4 in those of 5
          u64 fa=fac[g][td][n];ld rhs=(ld)fa*c*wi*wj*RR,lhs=(ld)v*1048576;cnt++;ld r=rhs>0?lhs/rhs:1e9L;
          if(t==0&&r>1-1e-9L){bad++;}if(r>worst[n])worst[n]=r;auto&q=fw[{g,td,n}];if(r>q)q=r;}}}
    }}
   fprintf(stderr,"t%d m%d\n",t,m);}
  printf("statement %s: %ld inequalities, %ld exact comparisons, %ld violations\n largest ratio by n:",t==0?"S1 colour-free part":"S2",cnt,close,bad);for(int n=0;n<27;n++)printf(" %.5Lf",worst[n]);puts("");
  if(t){string nm="need_"+to_string(t)+".txt";FILE*o=fopen(nm.c_str(),"w");for(auto&x:fw)fprintf(o,"%d %d %d %.18Lg\n",x.first[0],x.first[1],x.first[2],x.second);fclose(o);}else for(auto&x:fw)if(x.second>1)printf("  factor grp%d td%d n%d must rise by %.6Lf\n",x.first[0],x.first[1],x.first[2],x.second);
  // n >= 27: sum must be zero
  long nz=0;for(int n=27;n<=30;n++)for(int a=0;a<9;a++)for(int b=0;b<9;b++)if(n+a+b<=30)for(int ff=0;ff<=min(a,b);ff++){int C=38+ff-2*a-2*b-n;if(C>=0&&n-14<=C)nz++;}
  printf(" tuples with n >= 27 and n - 14 <= cap: %ld\n",nz);fflush(stdout);}
}
