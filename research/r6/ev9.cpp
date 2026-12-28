// ev7 mode DK W PB list : values of S1 / S2 for pairs of kings, same arithmetic as the kernel. mode S1: args kmf kmr kdf kdr ... ; prints value and growth
#include <bits/stdc++.h>
using namespace std;typedef unsigned long ul;
extern "C"{ struct Z{int a,s;ul*d;};
void __gmpz_init(Z*);void __gmpz_clear(Z*);void __gmpz_set(Z*,const Z*);void __gmpz_add(Z*,const Z*,const Z*);void __gmpz_mul_ui(Z*,const Z*,ul);
void __gmpz_addmul_ui(Z*,const Z*,ul);void __gmpz_mul(Z*,const Z*,const Z*);void __gmpz_mul_2exp(Z*,const Z*,ul);void __gmpz_fdiv_q_2exp(Z*,const Z*,ul);void __gmpz_and(Z*,const Z*,const Z*);
void __gmpz_ior(Z*,const Z*,const Z*);double __gmpz_get_d_2exp(long*,const Z*);void __gmpz_sub_ui(Z*,const Z*,ul);void __gmpz_set_ui(Z*,ul);void __gmpz_swap(Z*,Z*);size_t __gmpz_sizeinbase(const Z*,int);}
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
static const string D="/home/claude/r3/r6final/";
struct Mach{int sb,sa,Mb,ua,f1;vector<int> sig;vector<vector<ul>> top;vector<vector<array<vector<pair<ul,int>>,10>>> fn;};
Mach load(string m){Mach x;ifstream f(D+"mach_"+m+".txt");f>>x.sb>>x.sa>>x.Mb>>x.ua;string l;getline(f,l);getline(f,l);{stringstream s(l);int y;while(s>>y)x.sig.push_back(y);}int k;f>>k;int N=x.sig.size();for(int i=0;i<k;i++){vector<ul> v(N);for(auto&y:v)f>>y;x.top.push_back(v);}
 x.fn.resize(8);auto rd=[&](int d,int n){for(int i=0;i<n;i++){array<vector<pair<ul,int>>,10> r;for(auto&l:r){int m;f>>m;for(;m--;){ul a;int b;f>>a>>b;l.push_back({a,b});}}x.fn[d].push_back(r);}};
 for(int d=7;d>1;d--){f>>k;rd(d,k);}f>>k;for(int i=0;i<k;i++){int m;f>>m;for(;m--;){ul a,b;f>>a>>b;}}f>>k>>x.f1;rd(1,k);f>>k;rd(0,k);return x;}
int ktyp(int f,int r){int x=min(f,7-f),y=min(r,7-r);int a=min(x,y),b=max(x,y);return a==0?(b==0?0:b==1?1:2):a==1?(b==1?3:4):5;}
static const int WL[6]={920,905,890,875,860,860},WH[6]={960,945,945,930,923,930};
static const int EL[6]={25,37,50,4,25,25},EH[6]={25,55,55,43,13,43};
// terms: kind 0 empty 1 officer 2 pawn 3 white pawn 4 other king 5 own king ; o,w weights ; j next state
struct Tm{int k;ul e,w;int j;};struct Cel{int p,t;/*0 fr 1 rr 2 ll 3 mk*/vector<vector<Tm>> l;};
struct Fil{int kg;vector<Cel> c;vector<int> out;/*inner->border or -1*/vector<vector<int>> in;int sp=-1;};
int DK=4;
bool rkok(int dr,int t,int i,int&y){y=t==0?dr-i:t==1?dr:dr+i;return y>=0&&y<8;}
bool ex(int df,int dr,int side,int t,int i){int y;return i<=DK&&(side>0?df+i<8:df-i>=0)&&rkok(dr,t,i,y);}
int live(int df,int dr,int f){int m=0;for(int t=0;t<3;t++)if(f<=df?ex(df,dr,-1,t,df-f+1):ex(df,dr,1,t,f-df))m|=1<<t;return m;}
Fil fileS1(int F,int Rk,int df,int dr,int f,int td){Fil o;o.kg=f==F;bool kdf=f==df;for(int r=0;r<8;r++){Cel c;c.l.assign(8,{});int d=abs(f-df),dkr=abs(r-dr);
  // km position
  int kc=0;/*0 none 1 knight 2 line*/int t=-1;if(f==F){t=0;kc=2;}else{int a=abs(f-F);if(r==Rk+a)t=2,kc=2;else if(r==Rk)t=1,kc=2;else if(r+a==Rk)t=0,kc=2;else if(a*abs(r-Rk)==2)kc=1;}
  bool own=f==F&&r==Rk,oth=f==df&&r==dr;c.p=own?3:kc==2?((f==F?Rk<r:F<f)?1:2):0;c.t=t;bool pr=r>=1&&r<=6;bool spc=abs(f-F)==1&&r==Rk+1&&pr;if(spc)o.sp=r;
  // kd position
  int kk=0,kt=-1;bool nx=false;/*0 no 1 rt 2 lt 3 kd*/ if(df<8){if(oth)kk=3;else if(kdf){if(dkr<=DK){kt=0;kk=r>dr?1:2;nx=dkr+1<=DK&&(r>dr?r+1<8:r-1>=0);}}else if(d<=DK)for(int q=0;q<3;q++){int y;if(rkok(dr,q,d,y)&&y==r){kt=q;kk=f>df?1:2;nx=ex(df,dr,f>df?1:-1,q,d+1);}}}
  bool hn=df<8&&d*dkr==2;int e=kk==1||kk==2?EL[td]:hn?EH[td]:1;
  auto wgt=[&](int m8,bool seen){int k=(kk==1||kk==2)?(seen?WL[td]:1000):hn?WH[td]:1000;return (ul)((e*m8*k+999)/1000);};
  auto man=[&](vector<Tm>&l,bool seen,int j){if(own)l.push_back({5,1,0,j});else if(oth)l.push_back({4,1,0,j});else{l.push_back({1,wgt(kc==1?7:8,seen),wgt(6,seen),j});if(pr)l.push_back({spc?3:2,(ul)e,0,j});}};
  auto emp=[&](vector<Tm>&l,int j){if(!own&&!oth)l.push_back({0,(ul)e,0,j});};
  int nj=kdf?2:8;for(int j=0;j<nj;j++){auto&l=c.l[j];int b=kt>=0?1<<kt:0;
   if(kk==0){emp(l,j);man(l,false,j);}
   else if(kk==1){if(j&b){emp(l,nx?j:j-b);man(l,true,j-b);}else{emp(l,j);man(l,false,j);}}
   else if(kk==2){if(j&b){if(nx)emp(l,j);}else{emp(l,j);if(!nx)emp(l,j+b);man(l,false,j);man(l,true,j+b);}}
   else {int jb=dr>=1?1:0,ja=dr<=6?1:0;if(j==jb)man(l,false,ja);}}
  o.c.push_back(c);}
 o.in.assign(8,{});o.out.assign(8,-1);if(kdf){int L=0;for(int t=0;t<3;t++)if(ex(df,dr,-1,t,1))L|=1<<t;int Rr=0;for(int t=0;t<3;t++)if(ex(df,dr,1,t,1))Rr|=1<<t;o.in[L]={0};o.out[0]=Rr;}else for(int j=0;j<8;j++){o.in[j]={j};o.out[j]=j;}
 return o;}
double GRP=0;
double grow(const Fil&f){double g=f.kg?2:1;for(auto&c:f.c){double m=0;for(auto&l:c.l){double s=0;for(auto&t:l)s+=t.k==0?t.e:t.k==1?(c.p==0?t.e:c.p==1?max(t.e,t.w):t.e+t.w):t.k<=3?(c.p==2?4:2)*t.e:t.k==4?(c.p==2?2:1):1;m=max(m,s);}g*=max(m,1.);}return g;}
static int xt(int j,int t){return j+t==0?7:j+t==1?8+j:j+t+1;}static const int LEN[10]={0,1,2,3,4,5,6,1,2,2};
double grow2(const Fil&f,int jo){map<array<int,4>,double> me;function<double(int,int,int,int)> go=[&](int r,int p,int s,int j)->double{array<int,4> k={r,p,s,j};auto it=me.find(k);if(it!=me.end())return it->second;double v=0;if(r==8){v=p>6?0:pow(2.,p);}else{auto&c=f.c[r];for(auto&t:c.l[j])v+=t.k==0?t.e*go(r+1,p,s,t.j):t.k==1?(c.p==0?t.e:c.p==1?max(t.e,t.w):t.e+t.w)*go(r+1,p,s,t.j):t.k<=3?(c.p==2?2:1)*t.e*go(r+1,p+1,s,t.j):(c.p==2&&t.k==4?2:1)*go(r+1,p,s,t.j);}return me[k]=v;};double v=0;for(int i:f.in[jo])v+=go(0,0,-1,i);return v*(f.kg?2:1);}
// one file: V[state][function] -> out[state][function]
typedef vector<vector<I>> VS;
VS step(const Mach&m,int d,const Fil&f,const VS&V,const vector<int>&outs,int&s){double g=0;for(int j:outs)g=max(g,getenv("PBND")?grow(f):grow2(f,j));s=(int)floor(log2(g*1.0000001+1))+1;GRP=log2(grow(f));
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
  for(int j:outs){I y;for(int i:f.in[j])y=y+go(0,0,-1,i);if(f.kg)y=((y&M[3])+((y>>W)&M[3]))<<(7*W);out[j].push_back(y);}}
 {I o;for(auto&v:out)for(auto&x:v)__gmpz_ior(&o.z,&o.z,&x.z);int mb=0;for(int i=0;i<8*NR;i++){I d=(o>>(W*i))&ones(W);if(d.z.s)mb=max(mb,(int)__gmpz_sizeinbase(&d.z,2));}
  if(getenv("PR")){printf("file %d shift %d:",d,mb);for(int n=0;n<NR;n++){int m=0;for(int j=0;j<8;j++){I x=(o>>(W*(8*n+j)))&ones(W);if(x.z.s)m=max(m,(int)__gmpz_sizeinbase(&x.z,2));}printf(" %d",m);}puts("");}int pb=atoi(getenv("AP"));int t=max(0,mb-pb);GRP=mb;I r2=rp1*ones(t),h2=hi(t);for(auto&v:out)for(auto&x:v)x=((x+r2)>>t)&h2;s=t;}
 return out;}
double log2I(const I&x){long e;if(x.z.s==0)return -1e9;double d=__gmpz_get_d_2exp(&e,&x.z);return log2(d)+e;}
int main(int ac,char**av){string mode=av[1];DK=atoi(av[2]);W=atoi(av[3]);R=8*W;PB=atoi(av[4]);
 for(int t=0;t<4;t++)for(int i=0;i<8*NR+8;i++)if(t<3?((i>>t)&1)==0:i%8==0)M[t]=M[t]+(ones(W)<<(W*i));for(int j=0;j<8*NR;j++)rp1=rp1+(I(1)<<(W*j));
 Mach mm[2]={load("E"),load("I")};map<array<int,3>,double> fa[2];for(int k=0;k<2;k++){ifstream f(D+"factors_"+(k?"I":"E")+".txt");int e,d,n;double v;while(f>>e>>d>>n>>v)fa[k][{e,d,n}]=v;}
 // km squares given as FR ; all kd on files 0..3 unless a fifth.. argument "kd=fr"
 int kdf=-1,kdr=-1;vector<string> sq;for(int i=5;i<ac;i++){string s=av[i];if(s.substr(0,3)=="kd=")kdf=s[3]-'0',kdr=s[4]-'0';else sq.push_back(s);}
 map<array<int,2>,double> tot;map<int,int> hs,hp;double ns=0,nf=0;
 for(auto&q:sq){int F=q[0]-'0',Rk=q[1]-'0',tm=ktyp(F,Rk),g=tm==0?0:tm<3?2:5;map<array<int,2>,pair<VS,int>> mp;
  for(int df=0;df<4;df++)for(int dr=0;dr<8;dr++){if(kdf>=0&&(df!=kdf||dr!=kdr))continue;if(max(abs(df-F),abs(dr-Rk))<2)continue;int td=ktyp(df,dr);const Mach&m=mm[td>=3];VS V(8);int e=0;int b0=min(8,df+DK+1);
   for(int d=8;d>=0;d--){ // state before file d
     if(d==8){if(mp.count({td,8})){V=mp[{td,8}].first;}else{for(auto&v:m.top){I a;for(size_t n=0;n<v.size();n++)if(v[n]){I x=I(v[n])*(ul)fa[td>=3][{g,td,(int)n}];x=(x<<m.sig[n]);x=(PB-114-20>=0)?x<<(PB-134):(x+ones(134-PB))>>(134-PB);for(int j=0;j<8;j++)a=a+(x<<(W*(8*n+j)));}V[0].push_back(a);}mp[{td,8}]={V,0};}continue;}
     bool sh=d>=b0;if(sh&&mp.count({td,d})){V=mp[{td,d}].first;e=mp[{td,d}].second;continue;}
     Fil f=fileS1(F,Rk,sh?100:df,dr,d,td);vector<int> outs;int L=sh?0:live(df,dr,d);if(d==df)outs={L};else for(int j=0;j<8;j++)if((j&~L)==0)outs.push_back(j);if(d==0)outs={0};
     int s;V=step(m,d,f,V,outs,s);if(!sh)hs[s]++,hp[(int)GRP-s]++,ns+=outs.size(),nf++;e+=s+m.sb;if(sh)mp[{td,d}]={V,e};}
   I z;for(int j=0;j<8;j++)z=z+((V[0][0]>>(W*j))&ones(W));double Ew=0;for(int f=0;f<8;f++){Fil x=fileS1(F,Rk,df,dr,f,td);for(int r=0;r<8;r++){int e=1;int d=abs(f-df),k=abs(r-dr);if(f==df&&r==dr||f==F&&r==Rk)continue;bool line=(d==0||k==0||d==k)&&max(d,k)<=DK;if(line)e=EL[td];else if(d*k==2)e=EH[td];Ew+=log2(e);}}
   double v=log2I(z)+e+m.f1-Ew-(112+7*m.sb+m.ua)-(PB-114);tot[{tm,td}]+=exp2(v);if(kdf>=0||getenv("VB"))printf("%s %d%d %.7e digits %zu\n",q.c_str(),df,dr,exp2(v),__gmpz_sizeinbase(&z.z,2));fflush(stdout);}}
 for(auto&x:tot)printf("%s %d %d %d %.6e\n",mode.c_str(),DK,x.first[0],x.first[1],x.second);printf("shifts:");for(auto&x:hs)printf(" %d:%d",x.first,x.second);printf("\nproduct bound minus shift:");for(auto&x:hp)printf(" %d:%d",x.first,x.second);printf("\nmean states %.2f, operations %.3g\n",ns/nf,(double)nops);}
