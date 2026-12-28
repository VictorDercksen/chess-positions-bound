// ev7 mode DK W PB list : values of S1 / S2 for pairs of kings, same arithmetic as the kernel. mode S1: args kmf kmr kdf kdr ... ; prints value and growth
#include <bits/stdc++.h>
using namespace std;typedef unsigned long ul;
extern "C"{ struct Z{int a,s;ul*d;};
void __gmpz_init(Z*);void __gmpz_clear(Z*);void __gmpz_set(Z*,const Z*);void __gmpz_add(Z*,const Z*,const Z*);void __gmpz_mul_ui(Z*,const Z*,ul);
void __gmpz_addmul_ui(Z*,const Z*,ul);void __gmpz_mul(Z*,const Z*,const Z*);void __gmpz_mul_2exp(Z*,const Z*,ul);void __gmpz_fdiv_q_2exp(Z*,const Z*,ul);void __gmpz_and(Z*,const Z*,const Z*);
double __gmpz_get_d_2exp(long*,const Z*);void __gmpz_sub_ui(Z*,const Z*,ul);void __gmpz_set_ui(Z*,ul);void __gmpz_swap(Z*,Z*);size_t __gmpz_sizeinbase(const Z*,int);}
struct I{Z z;I(){__gmpz_init(&z);}I(const I&o){__gmpz_init(&z);__gmpz_set(&z,&o.z);}I(I&&o){__gmpz_init(&z);__gmpz_swap(&z,&o.z);}I&operator=(const I&o){__gmpz_set(&z,&o.z);return*this;}I&operator=(I&&o){__gmpz_swap(&z,&o.z);return*this;}~I(){__gmpz_clear(&z);}
 I(ul x){__gmpz_init(&z);__gmpz_set_ui(&z,x);}};
I operator+(const I&a,const I&b){I r;__gmpz_add(&r.z,&a.z,&b.z);return r;}
I operator*(const I&a,ul b){I r;__gmpz_mul_ui(&r.z,&a.z,b);return r;}
I operator*(const I&a,const I&b){I r;__gmpz_mul(&r.z,&a.z,&b.z);return r;}
I operator<<(const I&a,ul b){I r;__gmpz_mul_2exp(&r.z,&a.z,b);return r;}
I operator>>(const I&a,ul b){I r;__gmpz_fdiv_q_2exp(&r.z,&a.z,b);return r;}
I operator&(const I&a,const I&b){I r;__gmpz_and(&r.z,&a.z,&b.z);return r;}
int W=192,R=1536,PB=130;static const int NR=28;long nops=0;
I ones(ul k){I r=I(1)<<k;__gmpz_sub_ui(&r.z,&r.z,1);return r;}
I M[4],rp1;/*rows below NR*/
static const string D="/home/claude/r3/r6final2/";
struct Mach{int sb,sa,Mb,ua,f1;vector<int> sig;vector<vector<ul>> top;vector<vector<array<vector<pair<ul,int>>,10>>> fn;};
Mach load(string m){Mach x;ifstream f(m[0]=='/'?m:D+"mach_"+m+".txt");f>>x.sb>>x.sa>>x.Mb>>x.ua;string l;getline(f,l);getline(f,l);{stringstream s(l);int y;while(s>>y)x.sig.push_back(y);}int k;f>>k;int N=x.sig.size();for(int i=0;i<k;i++){vector<ul> v(N);for(auto&y:v)f>>y;x.top.push_back(v);}
 x.fn.resize(8);auto rd=[&](int d,int n){for(int i=0;i<n;i++){array<vector<pair<ul,int>>,10> r;for(auto&l:r){int m;f>>m;for(;m--;){ul a;int b;f>>a>>b;l.push_back({a,b});}}x.fn[d].push_back(r);}};
 for(int d=7;d>1;d--){f>>k;rd(d,k);}f>>k;for(int i=0;i<k;i++){int m;f>>m;for(;m--;){ul a,b;f>>a>>b;}}f>>k>>x.f1;rd(1,k);f>>k;rd(0,k);return x;}
int ktyp(int f,int r){int x=min(f,7-f),y=min(r,7-r);int a=min(x,y),b=max(x,y);return a==0?(b==0?0:b==1?1:2):a==1?(b==1?3:4):5;}
static const int WL[6]={915,895,880,875,860,855},WH[6]={952,940,935,930,923,920};
static const int EL[6]={53,56,25,8,50,38},EH[6]={60,50,54,50,13,25};
// terms: kind 0 empty 1 officer 2 pawn 3 white pawn 4 other king 5 own king ; o,w weights ; j next state
struct Tm{int k;ul e,w;int j;};struct Cel{int p,t;/*0 fr 1 rr 2 ll 3 mk*/vector<vector<Tm>> l;};
struct Fil{int kg;vector<Cel> c;vector<int> out;/*inner->border or -1*/vector<vector<int>> in;int sp=-1;};
int DK=4;
bool rkok(int dr,int t,int i,int&y){y=t==0?dr-i:t==1?dr:dr+i;return y>=0&&y<8;}
bool ex(int df,int dr,int side,int t,int i){int y;return i<=DK&&(side>0?df+i<8:df-i>=0)&&rkok(dr,t,i,y);}
int live(int df,int dr,int f){int m=0;for(int t=0;t<3;t++)if(f<=df?ex(df,dr,-1,t,df-f+1):ex(df,dr,1,t,f-df))m|=1<<t;return m;}
static const double RHO=1;static const double RN[31]={0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,.238,.199,.179,.159,.143,.122,.1,.085,0,0,0,0};static int NMIN=getenv("NMIN")?atoi(getenv("NMIN")):0;static int MD=0,ZZ=4,ZD=1,ONE=0;static const int EBAD=16;
Fil fileS1(int F,int Rk,int df,int dr,int f,int td){Fil o;o.kg=f==F;bool kdf=f==df;for(int r=0;r<8;r++){Cel c;c.l.assign(8,{});int d=abs(f-df),dkr=abs(r-dr);
  // km position
  int kc=0;/*0 none 1 knight 2 line*/int t=-1;if(f==F){t=0;kc=2;}else{int a=abs(f-F);if(r==Rk+a)t=2,kc=2;else if(r==Rk)t=1,kc=2;else if(r+a==Rk)t=0,kc=2;else if(a*abs(r-Rk)==2)kc=1;}
  bool own=f==F&&r==Rk,oth=f==df&&r==dr;c.p=own?3:kc==2?((f==F?Rk<r:F<f)?1:2):0;c.t=t;bool pr=r>=1&&r<=6;bool spc=abs(f-F)==1&&r==Rk+1&&pr;if(spc)o.sp=r;
  // kd position
  int kk=0,kt=-1;bool nx=false;/*0 no 1 rt 2 lt 3 kd*/ if(df<8){if(oth)kk=3;else if(kdf){if(dkr<=DK){kt=0;kk=r>dr?1:2;nx=dkr+1<=DK&&(r>dr?r+1<8:r-1>=0);}}else if(d<=DK)for(int q=0;q<3;q++){int y;if(rkok(dr,q,d,y)&&y==r){kt=q;kk=f>df?1:2;nx=ex(df,dr,f>df?1:-1,q,d+1);}}}
  bool hn=df<8&&d*dkr==2;int e=MD?EBAD:kk==1||kk==2?EL[td]:hn?EH[td]:1;
  auto wgt=[&](int m8,bool seen){int k=(kk==1||kk==2)?(seen?WL[td]:1000):hn?WH[td]:1000;if(!MD)return (ul)((e*m8*k+999)/1000);
   bool cd=((kk==1||kk==2)&&seen)||hn;auto w1=[&](int k,bool cd){bool X=(f+r)%2==0;long b=(long)ZZ*ZD;if(MD==3||X==(MD==1))b=(long)(m8<8?ZZ:ZD)*(cd?ZZ:ZD);long q=1000L*ZZ*ZD;return (ul)(((long)e*m8*k*b+q-1)/q);};
   ul v=w1(k,cd);if(ONE){v=w1(1000,false);if(hn)v=max(v,w1(WH[td],true));if(kk==1||kk==2)v=max(v,w1(WL[td],true));}return v;};
  auto man=[&](vector<Tm>&l,bool seen,int j){if(own)l.push_back({5,1,0,j});else if(oth)l.push_back({4,1,0,j});else{l.push_back({1,wgt(kc==1?7:8,seen),wgt(6,seen),j});if(pr)l.push_back({spc?3:2,(ul)e,0,j});}};
  auto emp=[&](vector<Tm>&l,int j){if(!own&&!oth)l.push_back({0,(ul)e,0,j});};
  if(ONE){auto&l=c.l[0];emp(l,0);man(l,false,0);o.c.push_back(c);continue;}int nj=kdf?2:8;for(int j=0;j<nj;j++){auto&l=c.l[j];int b=kt>=0?1<<kt:0;
   if(kk==0){emp(l,j);man(l,false,j);}
   else if(kk==1){if(j&b){emp(l,nx?j:j-b);man(l,true,j-b);}else{emp(l,j);man(l,false,j);}}
   else if(kk==2){if(j&b){if(nx)emp(l,j);}else{emp(l,j);if(!nx)emp(l,j+b);man(l,false,j);man(l,true,j+b);}}
   else {int jb=dr>=1?1:0,ja=dr<=6?1:0;if(j==jb)man(l,false,ja);}}
  o.c.push_back(c);}
 o.in.assign(8,{});o.out.assign(8,-1);if(ONE){o.in[0]={0};o.out[0]=0;return o;}if(kdf){int L=0;for(int t=0;t<3;t++)if(ex(df,dr,-1,t,1))L|=1<<t;int Rr=0;for(int t=0;t<3;t++)if(ex(df,dr,1,t,1))Rr|=1<<t;o.in[L]={0};o.out[0]=Rr;}else for(int j=0;j<8;j++){o.in[j]={j};o.out[j]=j;}
 return o;}
double GRP=0;
double grow(const Fil&f){double g=f.kg?2:1;for(auto&c:f.c){double m=0;for(auto&l:c.l){double s=0;for(auto&t:l)s+=t.k==0?t.e:t.k==1?(c.p==0?t.e:c.p==1?max(t.e,t.w):t.e+t.w):t.k<=3?(c.p==2?4:2)*t.e:t.k==4?(c.p==2?2:1):1;m=max(m,s);}g*=max(m,1.);}return g;}
static int xt(int j,int t){return j+t==0?7:j+t==1?8+j:j+t+1;}static const int LEN[10]={0,1,2,3,4,5,6,1,2,2};
double grow2(const Fil&f,int jo){map<array<int,4>,double> me;function<double(int,int,int,int)> go=[&](int r,int p,int s,int j)->double{array<int,4> k={r,p,s,j};auto it=me.find(k);if(it!=me.end())return it->second;double v=0;if(r==8){v=p>6?0:pow(2.,p);}else{auto&c=f.c[r];for(auto&t:c.l[j])v+=t.k==0?t.e*go(r+1,p,s,t.j):t.k==1?(c.p==0?t.e:c.p==1?max(t.e,t.w):t.e+t.w)*go(r+1,p,s,t.j):t.k<=3?(c.p==2?2:1)*t.e*go(r+1,p+1,s,t.j):(c.p==2&&t.k==4?2:1)*go(r+1,p,s,t.j);}return me[k]=v;};double v=0;for(int i:f.in[jo])v+=go(0,0,-1,i);return v*(f.kg?2:1);}
// one file: V[state][function] -> out[state][function]
typedef vector<vector<I>> VS;
VS step(const Mach&m,int d,const Fil&f,const VS&V,const vector<int>&outs,int&s){double g=0;for(int j:outs)g=max(g,grow2(f,j));s=(int)floor(log2(g*1.0000001+1))+1;GRP=log2(grow(f));
 static map<int,I> hc;auto hi=[&](int k){if(!hc.count(k)){I r;for(int i=0;i<8*NR+8;i++)r=r+(ones(W-k)<<(W*i));hc[k]=r;}return hc[k];};I rs=rp1*ones(s),rb=rp1*ones(m.sb),hs=hi(s),hb=hi(m.sb);
 VS out(8);for(int j:outs)out[j].reserve(m.fn[d].size());vector<bool> has(8);for(int j=0;j<8;j++)has[j]=!V[j].empty();
 for(auto&fn:m.fn[d]){vector<array<I,10>> A(8);for(int j=0;j<8;j++)if(has[j])for(int t=0;t<10;t++){I x;for(auto&y:fn[t])__gmpz_addmul_ui(&x.z,&V[j][y.second].z,y.first),nops++;x=((x+rb)>>m.sb)&hb;nops+=3;if(f.kg){I b=(x>>(7*W))&M[3];x=b+(b<<W);}A[j][t]=x;}
  map<array<int,4>,I> me;static const I zero;function<const I&(int,int,int,int)> go=[&](int r,int p,int s,int j)->const I&{if(r==8){int o=f.out[j];int ty=s<0?p:xt(s,p-s-1);if(o<0||!has[o]||p>6)return zero;return A[o][ty];}array<int,4> k={r,p,s,j};auto it=me.find(k);if(it!=me.end())return it->second;I v;auto&c=f.c[r];int lp=0;for(int q=r;q<8;q++)if(q>=1&&q<=6)lp++;
    for(auto&t:c.l[j]){if((t.k==2||t.k==3)&&p>=6)continue;const I&a=t.k==2?go(r+1,p+1,s,t.j):t.k==3?go(r+1,p+1,p,t.j):go(r+1,p,s,t.j);if(a.z.s==0)continue;ul h=(ul)W<<max(c.t,0);nops+=3;I y;
      if(t.k==0)y=a*t.e;
      else if(t.k==1){if(c.p==0)y=(a*t.e)>>R;else if(c.p==1){I l=a&M[c.t];y=(l*t.e+((l*t.w)<<h))>>R;}else y=((a&M[c.t])*t.e+((a>>h)&M[c.t])*t.w)>>R;}
      else if(t.k==5)y=((a>>W)&M[3])<<W;
      else{if(c.p==0)y=a*t.e;else if(c.p==1){I l=a&M[c.t];y=(l+(l<<h))*t.e;}else y=((a&M[c.t])+((a>>h)&M[c.t]))*t.e;}
      v=v+y;}
    return me[k]=v;};
  for(int j:outs){I y;for(int i:f.in[j])y=y+go(0,0,-1,i);if(f.kg)y=((y&M[3])+((y>>W)&M[3]))<<(7*W);out[j].push_back(((y+rs)>>s)&hs);}}
 return out;}
double log2I(const I&x){long e;if(x.z.s==0)return -1e9;double d=__gmpz_get_d_2exp(&e,&x.z);return log2(d)+e;}
int main(int ac,char**av){DK=getenv("DKK")?atoi(getenv("DKK")):4;W=256;R=8*W;PB=128;double T0=0,T1=0,T2=0,T3=0,T4=0;
 for(int t=0;t<4;t++)for(int i=0;i<8*NR+8;i++)if(t<3?((i>>t)&1)==0:i%8==0)M[t]=M[t]+(ones(W)<<(W*i));for(int j=0;j<8*NR;j++)rp1=rp1+(I(1)<<(W*j));
 Mach mb[2]={load("E"),load("I")};Mach ms[2]={load("/home/claude/wt-r6/research/r6/mach_Es.txt"),load("/home/claude/wt-r6/research/r6/mach_Is.txt")};Mach mt[2]={load("/home/claude/wt-r6/research/r6/mach_Et.txt"),load(getenv("IT")?getenv("IT"):"/home/claude/wt-r6/research/r6/mach_Is.txt")};Mach*mq[3]={mb,ms,mt};int WM=0;map<array<int,3>,double> fa[2],fB[2];for(int k=0;k<2;k++){ifstream f(D+"factorsB_"+(k?"I":"E")+".txt");int e,d,n;double v;while(f>>e>>d>>n>>v)fB[k][{e,d,n}]=v;}for(int k=0;k<2;k++){ifstream f(D+"factors_"+(k?"I":"E")+".txt");int e,d,n;double v;while(f>>e>>d>>n>>v)fa[k][{e,d,n}]=v;}
 for(int q=1;q<ac;q++){int F=av[q][0]-'0',Rk=av[q][1]-'0',tm=ktyp(F,Rk),g=tm==0?0:tm<3?2:5;
  auto run=[&](int md,int zz,int zd,int one,int df,int dr){MD=md;ZZ=zz;ZD=zd;ONE=one;double z=(double)zz/zd;int td=ktyp(df,dr);const Mach&m=mq[WM][td>=3];VS V(8);int e=0;
   for(auto&v:m.top){I a;for(size_t n=0;n<v.size();n++)if(v[n]&&!(md&&md<3&&(int)n<NMIN)){I x=I(v[n])*(ul)(md==0?fa[td>=3][{g,td,(int)n}]:md==3?fB[td>=3][{g,td,(int)n}]:fB[td>=3][{g,td,(int)n}]-fa[td>=3][{g,td,(int)n}]);x=(x<<m.sig[n]);x=(x+ones(6))>>6;for(int j=0;j<8;j++)a=a+(x<<(W*(8*n+j)));}V[0].push_back(a);}
   for(int d=7;d>=0;d--){Fil f=fileS1(F,Rk,df,dr,d,td);vector<int> outs;if(one)outs={0};else{int L=live(df,dr,d);if(d==df)outs={L};else for(int j=0;j<8;j++)if((j&~L)==0)outs.push_back(j);if(d==0&&df!=0)outs={0};}
    int s;V=step(m,d,f,V,outs,s);e+=s+m.sb;}
   int o0=0;for(int j=0;j<8;j++)if(!V[j].empty()){o0=j;break;}I z1;for(int j=0;j<8;j++)z1=z1+((V[o0][0]>>(W*j))&ones(W));double Ew=0;for(int f=0;f<8;f++)for(int r=0;r<8;r++){if(f==df&&r==dr||f==F&&r==Rk)continue;int e=1,d=abs(f-df),k=abs(r-dr);if(md)e=EBAD;else{bool line=(d==0||k==0||d==k)&&max(d,k)<=DK;if(line)e=EL[td];else if(d*k==2)e=EH[td];}Ew+=log2(e);}
   double v=log2I(z1)+e+m.f1-Ew-(112+7*m.sb+m.ua)-(PB-114);v=exp2(v);return md==0?v:md==3?v*6/(32.*z):v*RHO/z;};
  {int df=av[q][2]-'0',dr=av[q][3]-'0';double a=run(0,1,1,0,df,dr),b=0;printf("%d%d %d%d %d %.5e",F,Rk,df,dr,ktyp(df,dr),a);
   static const int Z[6][2]={{2,1},{5,2},{3,1},{4,1},{5,1},{7,1}};WM=2;for(auto&z:Z)printf(" %.5f",(run(1,z[0],z[1],0,df,dr)+run(2,z[0],z[1],0,df,dr))/a);
   {WM=2;double u=1e99;for(int z:{3,4,6})u=min(u,run(3,z,1,1,df,dr));printf(" | U one %.5f exact %.5f\n",u/a,run(3,4,1,0,df,dr)/a);}WM=0;fflush(stdout);}}}
