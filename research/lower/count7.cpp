// Lower bound for |V1| (P = empty).  Double arithmetic; every term is a product of nonnegative numbers except the inclusion-exclusion over knights next to a king
// (Bonferroni of odd order, a valid lower bound) and the "bad windows" subtraction, done in exact integers.
#include "phase.hpp"
typedef double D;struct RowC{int g,u,u1,acc;u64 X;};
struct Cls{int a,b,orb,A0;u64 C0;vector<int> L;vector<u64> W;map<string,RowC> T[2];King K[2];};
static vector<Cls> readD(const char*fn){vector<Cls> v;ifstream f(fn);string l;int side=0;while(getline(f,l)){istringstream is(l);string t;is>>t;if(t=="CLASS"){v.emplace_back();side=0;auto&c=v.back();unsigned long long m;is>>c.a>>c.b>>c.orb>>m>>c.A0;c.C0=m;c.K[0]=mkKing(c.a);c.K[1]=mkKing(c.b);}
   else if(t=="L"){auto&c=v.back();int x;while(is>>x)c.L.push_back(x);int k=0;for(int i=0;i<2;i++)for(auto&r:c.K[i].r)r.L=c.L[k++];}
   else if(t=="W"){unsigned long long m;while(is>>m)v.back().W.push_back(m);}
   else if(t=="T"){auto&c=v.back();int n;is>>n;int i=side++;for(int k=0;k<n;k++){getline(f,l);istringstream js(l);string s;RowC r;unsigned long long x;js>>s>>r.g>>r.u>>r.u1>>r.acc>>x;r.X=x;c.T[i][s+(char)('A'+r.g)]=r;}}}
  return v;}
// ---- summary of special men: colour i=0,1: k (non-bishops), missing q,r,n; bishops dark (c0,c1), light (c0,c1)
struct Sm{unsigned char k[2],q[2],r[2],n[2],bd[2],bl[2];};
static u64 enc(const Sm&s){u64 x=0;for(int i=0;i<2;i++){x=x<<4|s.k[i];x=x<<2|s.q[i];x=x<<2|s.r[i];x=x<<2|s.n[i];x=x<<3|s.bd[i];x=x<<3|s.bl[i];}return x;}
static Sm dec(u64 x){Sm s;for(int i=1;i>=0;i--){s.bl[i]=x&7;x>>=3;s.bd[i]=x&7;x>>=3;s.n[i]=x&3;x>>=2;s.r[i]=x&3;x>>=2;s.q[i]=x&3;x>>=2;s.k[i]=x&15;x>>=4;}return s;}
static Sm emptyS(){Sm s;for(int i=0;i<2;i++){s.k[i]=0;s.q[i]=1;s.r[i]=2;s.n[i]=2;s.bd[i]=s.bl[i]=0;}return s;}
static bool addm(Sm&s,int c,int kd,bool dark){if(kd==2){(dark?s.bd:s.bl)[c]++;return (dark?s.bd[0]+s.bd[1]:s.bl[0]+s.bl[1])<=4;}s.k[c]++;unsigned char&m=kd==0?s.q[c]:kd==1?s.r[c]:s.n[c];if(m)m--;return true;}
static bool mergeS(const Sm&a,const Sm&b,Sm&r){for(int i=0;i<2;i++){r.k[i]=a.k[i]+b.k[i];r.q[i]=max(0,a.q[i]+b.q[i]-1);r.r[i]=max(0,a.r[i]+b.r[i]-2);r.n[i]=max(0,a.n[i]+b.n[i]-2);r.bd[i]=a.bd[i]+b.bd[i];r.bl[i]=a.bl[i]+b.bl[i];}return r.bd[0]+r.bd[1]<=4&&r.bl[0]+r.bl[1]<=4;}
typedef unordered_map<u64,D> Poly;
struct Flat{static const u64 N=1u<<20;vector<u64> k;vector<D> v;vector<unsigned> t;Flat():k(N,~0ull),v(N,0){}inline void add(u64 x,D d){u64 h=(x*0x9e3779b97f4a7c15ull)>>44;while(k[h]!=x){if(k[h]==~0ull){k[h]=x;t.push_back(h);if(t.size()>N*3/4){puts("table full");exit(1);}break;}h=(h+1)&(N-1);}v[h]+=d;}void clear(){for(unsigned h:t){k[h]=~0ull;v[h]=0;}t.clear();}};static Flat FL;
static D Cb[70][70];static D WO[20][2][3][3];// words of length n over Q,R,N with needs
static D wtab[64][16];static map<array<int,3>,int> wid;// weights rho
static bool pred(int q,int r,int n,int u,int u1,int acc){if(q+r+n<u+1)return false;for(int a=0;a<=u1;a++)for(int b=0;a+b<=u1;b++){int c=u1-a-b;if((a&&!(acc&1))||(b&&!(acc&2))||(c&&!(acc&8)))continue;int Q=q-a,R=r-b,N=n-c;if(Q<0||R<0||N<0)continue;int f=u-u1;f-=min(f,N);if(Q+R-f>=1)return true;}return false;}
static int omega(int u,int u1,int acc){if(!u1)acc=11;auto it=wid.find({u,u1,acc});if(it!=wid.end())return it->second;int id=wid.size();wid[{u,u1,acc}]=id;for(int zc=0;zc<16;zc++){D mn=1;for(int zo=max(0,6-zc);zo+zc<=15;zo++)for(int nq=0;nq<2;nq++)for(int nr=0;nr<3;nr++)for(int nn=0;nn<3;nn++){D v=0,w=0;for(int q=0;q<=zc;q++)for(int r=0;q+r<=zc;r++){int n=zc-q-r;D m=Cb[zc][q]*Cb[zc-q][r]*WO[zo][max(0,nq-q)][max(0,nr-r)][max(0,nn-n)];w+=m;if(pred(q,r,n,u,u1,acc))v+=m;}if(w>0)mn=min(mn,v/w);}wtab[id][zc]=mn*(1-1e-12);}return id;}
struct GKey{int om,X,dk,lt,zo,sig;bool operator<(const GKey&o)const{return tie(om,X,dk,lt,zo,sig)<tie(o.om,o.X,o.dk,o.lt,o.zo,o.sig);}};
struct Grp{GKey k;vector<pair<Sm,D>> p;};
// fine states of one side
static vector<Grp> side(const vector<Cls>&cl,const vector<int>&earlier,int ci,int i){const Cls&c=cl[ci];const King&Q=c.K[i];int n=Q.r.size();u64 Zo=c.K[1-i].z,Zi=Q.z;map<GKey,Poly> G;vector<int> code(n);
  auto lookup=[&](const Cls&d,const vector<int>&cd)->const RowC*{string st(n,'0');int g=-1;for(int j=0;j<n;j++){int L=d.K[i].r[j].L,len=Q.r[j].sq.size(),x=cd[j];if(x==0)continue;if(x==1){if(L>=2&&g<0)g=j;}else if(x==30){if(L<len)return nullptr;st[j]='8';}else{int e=x%10;if(e>L)return nullptr;if(x<20){if(g<0)g=j;}else st[j]='0'+e;}}if(g<0)return nullptr;auto it=d.T[i].find(st+(char)('A'+g));return it==d.T[i].end()?nullptr:&it->second;};
  vector<char> mer(n,1);for(int j=0;j<n;j++){if(c.K[i].r[j].L>=2)mer[j]=0;for(int e:earlier)if(cl[e].K[i].r[j].L>=2)mer[j]=0;} // merged: it does not matter whether the adjacent man is a tempo man
  function<void(int)> rec=[&](int k){if(k<n){int L=Q.r[k].L,len=Q.r[k].sq.size();code[k]=0;rec(k+1);if(len>=2&&!mer[k]&&!(c.C0>>Q.r[k].sq[1]&1)&&Q.r[k].sq[1]!=c.a&&Q.r[k].sq[1]!=c.b){code[k]=1;rec(k+1);}for(int j=2;j<=L;j++){code[k]=10+j;rec(k+1);code[k]=20+j;rec(k+1);}if(L==len){code[k]=30;rec(k+1);}return;}
     const RowC*r=lookup(c,code);if(!r)return;GKey ky;ky.sig=0;for(size_t e=0;e<earlier.size();e++)if(lookup(cl[earlier[e]],code))ky.sig|=1<<e;ky.om=omega(r->u,r->u1,r->acc);ky.X=pc(r->X);u64 used=0;Poly P;P[enc(emptyS())]=1;
     // note on code 0 with a tempo-capable man: "adjacent, own line piece, next square empty" is code 1; code 0 = every other adjacent man.
     vector<int> occNext;for(int j=0;j<n;j++){auto&R=Q.r[j];int x=code[j],len=R.sq.size();bool orth=R.d%2==0;int s;bool dark;auto mul=[&](vector<pair<int,int>> op,int sq){Poly N;dark=DK>>sq&1;for(auto&t:P)for(auto&o:op){if(o.second==3&&o.first==1-i&&(Zi>>sq&1))continue;if(o.second==3&&o.first==i&&(Zo>>sq&1))continue;Sm m=dec(t.first);if(addm(m,o.first,o.second,dark))N[enc(m)]+=t.second;}P.swap(N);};
        vector<pair<int,int>> sl={{i,0},{i,orth?1:2}},ns={{i,3},{i,orth?2:1},{1-i,3},{1-i,orth?2:1}};
        if(x==30){for(int q:R.sq)used|=1ull<<q;continue;}
        if(x==0){used|=1ull<<R.sq[0];if(len==1||mer[j]){auto a=ns;a.insert(a.end(),sl.begin(),sl.end());mul(a,R.sq[0]);}else{ // non-line men, or line men whose next square is occupied
              occNext.push_back(j);}continue;}
        if(x==1){used|=1ull<<R.sq[0]|1ull<<R.sq[1];mul(sl,R.sq[0]);continue;}
        int e=x%10;for(int q=0;q<e;q++)used|=1ull<<R.sq[q];mul(x<20?sl:ns,R.sq[e-1]);}
     // adjacent, code 0, len>=2: lower bound by the non-line men only plus line men with an occupied next square (that man is a further special man)
     function<void(size_t,Poly,u64)> fin=[&](size_t q,Poly cur,u64 us){if(q==occNext.size()){GKey k2=ky;u64 out=us;k2.dk=pc(out&DK);k2.lt=pc(out&~DK);k2.zo=pc(out&Zo);auto&g=G[k2];for(auto&t:cur)g[t.first]+=t.second;return;}
        auto&R=Q.r[occNext[q]];bool orth=R.d%2==0;auto app=[&](const Poly&A,vector<pair<int,int>> op,int sq){Poly N;bool dk=DK>>sq&1;for(auto&t:A)for(auto&o:op){if(o.second==3&&((o.first==1-i&&(Zi>>sq&1))||(o.first==i&&(Zo>>sq&1))))continue;Sm m=dec(t.first);if(addm(m,o.first,o.second,dk))N[enc(m)]+=t.second;}return N;};
        vector<pair<int,int>> sl={{i,0},{i,orth?1:2}},ns={{i,3},{i,orth?2:1},{1-i,3},{1-i,orth?2:1}};
        fin(q+1,app(cur,ns,R.sq[0]),us);
        int nx=R.sq[1];if(c.C0>>nx&1||(1ull<<nx)&(1ull<<c.a|1ull<<c.b))return; // next square not outside: drop this part (lower bound)
        // next square occupied = next square arbitrary - next square empty
        Poly sp=app(cur,sl,R.sq[0]);fin(q+1,sp,us);for(auto&t:sp)t.second=-t.second;fin(q+1,sp,us|1ull<<nx);};
     fin(0,P,used);};
  rec(0);vector<Grp> v;for(auto&g:G){Grp x;x.k=g.first;for(auto&t:g.second)if(t.second!=0)x.p.push_back({dec(t.first),t.second});if(x.p.size())v.push_back(x);}return v;}
int main(int argc,char**argv){load("gc6b.txt");for(int n=0;n<70;n++){Cb[n][0]=1;for(int k=1;k<70;k++)Cb[n][k]=n?Cb[n-1][k-1]+(k<=n-1?Cb[n-1][k]:0):0;}
 for(int z=0;z<20;z++)for(int a=0;a<2;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){D s=0;for(int q=a;q<=z;q++)for(int r=b;q+r<=z;r++)if(z-q-r>=c)s+=Cb[z][q]*Cb[z-q][r];WO[z][a][b][c]=s;}
 auto cl=readD(argv[1]);vector<int> todo;{ifstream tf(argv[2]);int x;while(tf>>x)todo.push_back(x);}(void)argv[3];int ord=argc>4?atoi(argv[4]):3;D grand=0;
 for(int ci:todo){clock_t t0=clock();auto&c=cl[ci];const int mm=(c.a%8==0||c.a%8==7)&&(c.a/8==0||c.a/8==7)||c.a==3?11:12;/* smallest number of men of a side besides the king */vector<int> ear;for(int j=0;j<ci;j++)if(cl[j].a==c.a&&cl[j].b==c.b)ear.push_back(j);
   auto GA=side(cl,ear,ci,0),GB=side(cl,ear,ci,1);D keep=argc>6?atof(argv[6]):1;
   auto thin=[&](vector<Grp>&G){vector<D> e;D t=0;auto est=[&](const pair<Sm,D>&x){auto&S=x.first;return x.second*pow(.0905,S.k[0]+S.k[1]+S.bd[0]+S.bd[1]+S.bl[0]+S.bl[1]);};for(auto&g:G)for(auto&x:g.p){e.push_back(est(x));t+=e.back();}sort(e.rbegin(),e.rend());D a=0,th=0;for(D v:e){a+=v;if(a>=keep*t){th=v;break;}}if(keep>=1)return;vector<Grp> H;for(auto&g:G){Grp h;h.k=g.k;for(auto&x:g.p)if(est(x)>=th)h.p.push_back(x);if(h.p.size())H.push_back(h);}G.swap(H);};thin(GA);thin(GB);size_t na=0,nb=0;for(auto&g:GA)na+=g.p.size();for(auto&g:GB)nb+=g.p.size();
   // C0: number of placements (z nonbishops, x dark, y light) with some window with <=5 men, <=3, <=3
   int nd=pc(c.C0&DK),nl=pc(c.C0&~DK);typedef map<array<int,3>,__int128> P3;auto regn=[&](int d,int l){P3 p;for(int x=0;x<=4&&x<=d;x++)for(int y=0;y<=4&&y<=l;y++)for(int z=0;z<=d+l-x-y&&x+y+z<=20;z++)p[{z,x,y}]=(__int128)(Cb[d][x]*Cb[l][y])*(__int128)Cb[d+l-x-y][z];return p;};
   auto conv=[&](const P3&a,const P3&b){P3 r;for(auto&s:a)for(auto&t:b){array<int,3> k={s.first[0]+t.first[0],s.first[1]+t.first[1],s.first[2]+t.first[2]};if(k[1]<=4&&k[2]<=4&&k[0]+k[1]+k[2]<=20)r[k]+=s.second*t.second;}return r;};
   P3 bad;bad[{0,0,0}]=1;int wd=0;for(size_t w=0;w<c.W.size();w++){P3 b=regn(6,6),b2;for(auto&t:b)if(!(t.first[0]+t.first[1]+t.first[2]<=5&&t.first[1]<=3&&t.first[2]<=3))b2.insert(t);bad=conv(bad,b2);wd+=6;}bad=conv(bad,regn(nd-wd,nl-wd));P3 pos=regn(nd,nl);static D P0[21][5][5];memset(P0,0,sizeof P0);for(auto&t:pos){__int128 v=t.second-(bad.count(t.first)?bad[t.first]:0);P0[t.first[0]][t.first[1]][t.first[2]]=(D)v;}
   u64 S0=~(c.C0|1ull<<c.a|1ull<<c.b);int D0=pc(S0&DK),L0=pc(S0&~DK);bool za=!(DK>>c.a&1),zb=!(DK>>c.b&1);/* knight squares of a have the other colour: dark iff a is light */
   // combine sides
   struct CK{int o1,o2,X,dk,lt,ma,mb;bool operator<(const CK&o)const{return tie(o1,o2,X,dk,lt,ma,mb)<tie(o.o1,o.o2,o.X,o.dk,o.lt,o.ma,o.mb);}};
   // knight squares: Za forbids knights of colour 1, Zb of colour 0.  used squares of Za can only lie in zone b and vice versa
   map<CK,vector<pair<const Grp*,const Grp*>>> M;for(auto&x:GA)for(auto&y:GB){if(x.k.sig&y.k.sig)continue;CK k{x.k.om,y.k.om,x.k.X+y.k.X,D0-x.k.dk-y.k.dk,L0-x.k.lt-y.k.lt,pc(c.K[0].z)-y.k.zo,pc(c.K[1].z)-x.k.zo};if(k.dk<0||k.lt<0||k.X>c.A0)continue;M[k].push_back({&x,&y});}
   D tot=0,kpos=0,neg=0;int nneg=0;size_t terms=0;static D Om[5][5][20][24];static D Mt[62][20][20];static bool mi=false;if(!mi){mi=true;for(int q=0;q<62;q++)for(int i=0;i<20;i++)for(int j=0;j<20;j++)Mt[q][i][j]=i+j<=q?Cb[q][i+j]*Cb[i+j][i]:0;}
   // order the keys by a rough estimate of their weight and stop after the fraction `frac` (the rest is dropped: still a lower bound)
   vector<pair<D,const pair<const CK,vector<pair<const Grp*,const Grp*>>>*>> ks;D et=0;{map<const Grp*,array<D,20>> sm;auto mk=[&](const vector<Grp>&G){for(auto&g:G){array<D,20> a{};for(auto&t:g.p){auto&S=t.first;a[S.k[0]+S.k[1]+S.bd[0]+S.bd[1]+S.bl[0]+S.bl[1]]+=t.second;}sm[&g]=a;}};mk(GA);mk(GB);int c0=pc(c.C0);for(auto&kv:M){D e=0;int S=kv.first.dk+kv.first.lt+c0;for(auto&pr:kv.second){auto&A=sm[pr.first];auto&B=sm[pr.second];for(int i=0;i<14;i++)if(A[i]>0)for(int j=0;j<14;j++)if(B[j]>0){int r=26-i-j;if(r<=S&&r>=0)e+=A[i]*B[j]*Cb[S][r]*pow(8.0,r-26);}}int room=c.A0-kv.first.X;D pr=0;for(int z=0;z<=room&&z<=c0;z++)pr+=Cb[c0][z]*pow(.42,z)*pow(.58,c0-z);e*=pr;ks.push_back({e,&kv});et+=e;}sort(ks.begin(),ks.end(),[](auto&x,auto&y){return x.first>y.first;});}
   D frac=argc>5?atof(argv[5]):1,ea=0;size_t used=0;if(0)for(auto&kv:M)for(auto&pr:kv.second){}
   {size_t n=0;for(;n<ks.size()&&(frac>=1||ea<=frac*et);n++)ea+=ks[n].first;ks.resize(n);sort(ks.begin(),ks.end(),[](auto&x,auto&y){auto&a=x.second->first;auto&b=y.second->first;return tie(a.o1,a.o2,a.X)<tie(b.o1,b.o2,b.X);});}
   typedef array<array<array<array<D,20>,16>,5>,5> HA;map<pair<int,int>,unique_ptr<HA>> HC;int po1=-1,po2=-1,pX=-1;
   auto getH=[&](int o1,int o2,int room,int dk,int lt)->const HA&{auto&h=HC[{dk,lt}];if(h)return *h;h.reset(new HA());HA&H=*h;memset(&H,0,sizeof(HA));
      for(int xc=0;xc<=4;xc++)for(int yc=0;yc<=4;yc++)for(int zc=0;zc+xc+yc<=room&&zc<=20;zc++){D p=P0[zc][xc][yc];if(p<=0)continue;for(int z1c=0;z1c<=zc&&z1c<16;z1c++){int z2c=zc-z1c;if(z2c>15)continue;D A=p*Cb[zc][z1c]*wtab[o1][z1c]*wtab[o2][z2c];if(A<=0)continue;
          for(int xo=0;xo+xc<=4&&xo<=dk;xo++)for(int yo=0;yo+yc<=4&&yo<=lt;yo++){D q=A*Cb[dk][xo]*Cb[lt][yo];int sq=dk+lt-xo-yo;for(int z1o=0;z1o+z1c<16;z1o++){D*o=&H[xc+xo][yc+yo][z1c+z1o][z2c];const D*m=Mt[sq][z1o];int n=20-z2c;for(int j=0;j<n;j++)o[j]+=q*m[j];}}}}
      return H;};
   for(auto&kq:ks){used++;auto&kv=*kq.second;if(kv.first.o1!=po1||kv.first.o2!=po2||kv.first.X!=pX){HC.clear();po1=kv.first.o1;po2=kv.first.o2;pX=kv.first.X;}const CK&k=kv.first;FL.clear();for(auto&pr:kv.second)for(auto&s:pr.first->p)for(auto&t:pr.second->p){Sm r;if(mergeS(s.first,t.first,r))FL.add(enc(r),s.second*t.second);}terms+=FL.t.size();int room=c.A0-k.X;D kt=0;
     for(int k1=0;k1<=k.ma&&k1<=ord;k1++)for(int k2=0;k2<=k.mb&&k1+k2<=ord;k2++){ // k1 forced knights of colour 1 on Za, k2 of colour 0 on Zb
        D sg=((k1+k2)&1?-1:1)*Cb[k.ma][k1]*Cb[k.mb][k2];int dk=k.dk-(za?k1:0)-(zb?k2:0),lt=k.lt-(za?0:k1)-(zb?0:k2);if(dk<0||lt<0)continue;
        memset(Om,0,sizeof Om);bool any=false;
        for(unsigned h:FL.t){struct{u64 first;D second;}t{FL.k[h],FL.v[h]};Sm s=dec(t.first);s.k[1]+=k1;s.n[1]=max(0,(int)s.n[1]-k1);s.k[0]+=k2;s.n[0]=max(0,(int)s.n[0]-k2);int men=s.k[0]+s.k[1]+s.bd[0]+s.bd[1]+s.bl[0]+s.bl[1];int R=26-men;
           for(int x=0;x+s.bd[0]+s.bd[1]<=4;x++)for(int y=0;y+s.bl[0]+s.bl[1]<=4;y++){int z=R-x-y;if(z<0)continue;for(int i=0;i<=x;i++){if(s.bd[0]+i<1||s.bd[1]+x-i<1)continue;for(int j=0;j<=y;j++){if(s.bl[0]+j<1||s.bl[1]+y-j<1)continue;D f=t.second*Cb[x][i]*Cb[y][j];int w0=s.k[0]+s.bd[0]+s.bl[0]+i+j;for(int z1=max(0,mm-w0);z1<=z&&z1<=26-mm-w0;z1++){int z2=z-z1;if(z1>19||z2>19)continue;Om[x][y][z1][z2]+=f*WO[z1][s.q[0]][s.r[0]][s.n[0]]*WO[z2][s.q[1]][s.r[1]][s.n[1]];any=true;}}}}}
        if(!any)continue;D sub=0;
        const HA&H=getH(k.o1,k.o2,room,dk,lt);for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int i=0;i<16;i++)for(int j=0;j<20;j++)sub+=H[x][y][i][j]*Om[x][y][i][j];
        kt+=sg*sub;}
     /* kt is a lower bound for a number >= 0 */if(kt>0){tot+=kt;kpos+=kt;}else{neg+=kt;nneg++;if(getenv("DBG")&&nneg<15)fprintf(stderr,"om %d %d X %d dk %d lt %d ma %d mb %d est %.3g kt %.4g\n",k.o1,k.o2,k.X,k.dk,k.lt,k.ma,k.mb,0.0,kt);}}
   if(getenv("DBG"))fprintf(stderr,"neg keys %d sum %.4g pos %.4g\n",nneg,2*neg*c.orb,2*kpos*c.orb);D val=2*tot*c.orb;grand+=val;printf("%d %c%d%c%d orb %d groups %zu/%zu %zu/%zu keys %zu terms %zu value %.6e  total %.6e  %.1fs\n",ci,'a'+c.a%8,c.a/8+1,'a'+c.b%8,c.b/8+1,c.orb,GA.size(),na,GB.size(),nb,used,terms,val,grand,(clock()-t0)/1e6);fflush(stdout);}
}
