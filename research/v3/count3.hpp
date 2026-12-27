// exact integer lower bound for the number of positions of one skeleton (one side to move), exactly one white pawn, 25 officers.
#pragma once
#include "close3.hpp"
#ifdef EXACT
typedef unsigned __int128 U;
#else
typedef double U;// all sums have non-negative terms; error bound in the report
#endif
static const int SC=256;
static U Cb[65][65];
static U STR[2][3][7][8][27];// strings of m letters Q R N with Q>=a R>=b N>=c Q+R>=e
static int GMN[7][7][3][3],GMX[7][7][3][3];// share of good placements * SC, smallest (not only knights) and largest, by white QRN, black QRN, dark, light bishops; 0 = class not used
static void initcount(const char*wt){ for(int n=0;n<65;n++){Cb[n][0]=1;for(int k=1;k<=n;k++)Cb[n][k]=Cb[n-1][k-1]+(k<=n-1?Cb[n-1][k]:0);}
  for(int m=0;m<27;m++)for(int q=0;q<=m;q++)for(int r=0;q+r<=m;r++){int n=m-q-r;U v=Cb[m][q]*Cb[m-q][r];for(int a=0;a<2;a++)for(int b=0;b<3;b++)for(int c=0;c<7;c++)for(int e=0;e<8;e++)if(q>=a&&r>=b&&n>=c&&q+r>=e)STR[a][b][c][e][m]+=v;}
  static bool seen[7][7][3][3];memset(GMN,0,sizeof GMN);memset(GMX,0,sizeof GMX); for(auto&x:GMN)for(auto&y:x)for(auto&z:y)for(auto&w:z)w=1<<20;
  ifstream f(wt);string k;long T,G;int q;map<array<int,8>,pair<long,long>> M;while(f>>k>>T>>G>>q){array<int,8> n;for(int i=0;i<8;i++)n[i]=k[i]-'0';for(int s=0;s<4;s++){auto b=n;if(s&1)for(int i=0;i<4;i++)swap(b[i],b[i+4]);if(s&2){swap(b[1],b[2]);swap(b[5],b[6]);}M[b]={T,G};}for(int i=0;i<q;i++){int j;string l;long a,b,c;f>>j>>l>>a>>b>>c;}}
  // every content of a class (at least one white and one black man of kind Q R N, not only knights, at most 2+2 bishops, at most 6 men) must be in the table
  for(int ow=0;ow<7;ow++)for(int nw=0;ow+nw<7;nw++)for(int ob=0;ow+nw+ob<7;ob++)for(int nb=0;ow+nw+ob+nb<7;nb++)if(ow+nw&&ob+nb&&ow+ob)for(int dw=0;dw<3;dw++)for(int db=0;dw+db<3;db++)for(int lw=0;lw<3;lw++)for(int lb=0;lw+lb<3;lb++)if(ow+nw+ob+nb+dw+db+lw+lb<7){array<int,8> n={ow,dw,lw,nw,ob,db,lb,nb};auto it=M.find(n);int&mn=GMN[ow+nw][ob+nb][dw+db][lw+lb],&mx=GMX[ow+nw][ob+nb][dw+db][lw+lb];if(it==M.end()){mn=0;mx=SC;continue;}mn=min<long>(mn,it->second.second*SC/it->second.first);mx=max<long>(mx,(it->second.second*SC+it->second.first-1)/it->second.first);}
  for(auto&x:GMN)for(auto&y:x)for(auto&z:y)for(auto&w:z)if(w==1<<20)w=0; }
// placements table.  key: dark, light squares of the rest (windows included), men n, number of disjoint windows (1, 2)
// value for white QRN mw (black follows), dark bishops Dt, light Lt: L lower sum, N[kw][kb] part whose window letters could be only knights, Up upper sum
struct PT{ int n; U L[17][5][5],N[17][5][5],Up[17][5][5]; };
struct Cl{int w,b,d,l;U W;int mn,mx;};static vector<Cl> CLS;
static void mkcls(){for(int w=1;w<6;w++)for(int b=1;w+b<7;b++)for(int d=0;d<3;d++)for(int l=0;l<3;l++)if(w+b+d+l<7&&GMN[w][b][d][l]>0)CLS.push_back({w,b,d,l,Cb[6][d]*Cb[6][l]*Cb[12-d-l][w+b]*Cb[w+b][w],GMN[w][b][d][l],GMX[w][b][d][l]});}
static inline U plc(int sd,int sl,int d,int l,int w,int b){if(d<0||l<0||w<0||b<0||d>sd||l>sl||w+b>sd+sl-d-l)return 0;return Cb[sd][d]*Cb[sl][l]*Cb[sd+sl-d-l][w+b]*Cb[w+b][w];}
static const PT& placements(int sd,int sl,int n,int nw){static unordered_map<int,PT*> H;int key=((sd*64+sl)*64+n)*4+nw;auto it=H.find(key);if(it!=H.end())return *it->second;PT*p=new PT();memset(p,0,sizeof *p);p->n=n;
  for(int D=0;D<5;D++)for(int L=0;L<5;L++)for(int mw=0;mw+D+L<=n&&mw<17;mw++){int mb=n-D-L-mw; for(auto&c:CLS){U r1=plc(sd-6,sl-6,D-c.d,L-c.l,mw-c.w,mb-c.b)*c.W; if(!r1)continue; U tot=r1;
       if(nw==2){U ex=0;for(auto&e:CLS)ex+=plc(sd-12,sl-12,D-c.d-e.d,L-c.l-e.l,mw-c.w-e.w,mb-c.b-e.b)*e.W;tot+=r1-ex*c.W;/* second window good, first one not of an allowed class */}
       p->L[mw][D][L]+=tot*c.mn;p->Up[mw][D][L]+=tot*c.mx;p->N[mw][D][L]+=tot*c.mn;}}
  H[key]=p;return *p;}
// one frozen first man: white letters allowed (bits Q R B N), black letters allowed, dark?, next to the black king (white men there are not at hand later), next to the white king
struct GT{unsigned char w,b,dark,xw,xb;bool operator<(const GT&o)const{return tie(w,b,dark,xw,xb)<tie(o.w,o.b,o.dark,o.xw,o.xb);}bool operator==(const GT&o)const{return tie(w,b,dark,xw,xb)==tie(o.w,o.b,o.dark,o.xw,o.xb);}};
struct Th{ signed char c1,c2,d,l,o,r,r4; signed char nd[9]; };// side thresholds: N>=c1, Q+R>=c2, Q+R+N>=o+(d-Bd)+ +(l-Bl)+ +r (rest men); with b dark, b' light bishops at hand later (>=1 each): Q+R+N at hand later >= nd[b,b']+r4
struct Sig{vector<GT> g;Th t[2];bool operator<(const Sig&o)const{if(g<o.g)return true;if(o.g<g)return false;return memcmp(t,o.t,sizeof t)<0;}};
// Q tensor: number of labellings of the first men and letter strings of the rest, for white QRN mw in the rest, bishops Dt, Lt of the rest (colours included)
static const int MM=17;typedef U Arr[MM][5][5];struct QT{int n;Arr v;};
// xn: letters fixed to N (white, black)
static void letters(const vector<pair<GT,int>>&S,int side,map<array<signed char,8>,U>&out){out.clear();out[{0,0,0,0,0,0,0,0}]=1;for(auto&p:S)for(int e=0;e<p.second;e++){map<array<signed char,8>,U> nx;int al=side?p.first.b:p.first.w;bool ex=side?p.first.xb:p.first.xw;for(auto&s:out)for(int k=0;k<4;k++)if(al>>k&1){auto a=s.first;if(k==0)a[0]=min(1,a[0]+1);if(k==1)a[1]=min(2,a[1]+1);if(k==3)a[2]=min(2,a[2]+1);if(k==2){a[p.first.dark?4:5]++;if(!ex)a[p.first.dark?6:7]++;if(a[4]>3||a[5]>3)continue;}else if(!ex)a[3]++;nx[a]+=s.second;}out.swap(nx);}}
static long NQ=0;
static const QT& qtensor(const Sig&s,int xw,int xb){ static map<pair<Sig,int>,QT*> H;if(H.size()>25000){for(auto&h:H)delete h.second;H.clear();}auto key=make_pair(s,xw*4+xb);auto it=H.find(key);if(it!=H.end())return *it->second;NQ++;QT*q=new QT();memset(q,0,sizeof *q);int g=s.g.size(),n=25-g;q->n=n;
  vector<pair<GT,int>> ty;for(auto&x:s.g){if(ty.size()&&ty.back().first==x)ty.back().second++;else ty.push_back({x,1});}
  struct En{int gd,gl;U f[4][4][27];};struct Fl{signed char D,L,gd,gl,m;U v;};struct SV{vector<Fl> v;/* black */ U w[3][3][5][16];/* white: sums over dark (light) bishops in all <= 1+first (second) index; rest men = 10+z-ns */}; struct SK{unsigned __int128 s;int t;bool operator==(const SK&o)const{return s==o.s&&t==o.t;}};struct HK{size_t operator()(const SK&k)const{u64 a=(u64)k.s,b=(u64)(k.s>>64);u64 h=a*0x9E3779B97F4A7C15ull;h^=h>>32;h+=b*0xC2B2AE3D27D4EB4Full;h^=h>>29;h=(h+(u64)k.t)*0xBF58476D1CE4E5B9ull;return h^(h>>31);}};
  static map<GT,int> TI;static map<vector<signed char>,int> TH;auto thid=[&](int c,int f){vector<signed char> w((const signed char*)&s.t[c],(const signed char*)&s.t[c]+sizeof(Th));w.push_back(c);w.push_back(f);auto i=TH.find(w);if(i!=TH.end())return i->second;int z=TH.size();return TH[w]=z;};int tw=thid(0,xw),tb=thid(1,xb);
  static unordered_map<SK,SV*,HK> HS;if(HS.size()>25000){for(auto&h:HS)delete h.second;HS.clear();} auto side=[&](const vector<pair<GT,int>>&S,unsigned __int128 sk,int c,int fixed)->const SV&{SK k{sk,c?tb:tw};auto ih=HS.find(k);if(ih!=HS.end())return *ih->second;map<array<signed char,8>,U> M;letters(S,c,M);const Th&t=s.t[c];vector<En> E;for(auto&m:M){auto&a=m.first;En*e=0;for(auto&x:E)if(x.gd==a[4]&&x.gl==a[5])e=&x;if(!e){E.push_back({a[4],a[5],{}});e=&E.back();memset(e->f,0,sizeof e->f);}
      for(int D=0;D<4;D++)for(int L=0;L<4;L++){if(D+a[4]<1||L+a[5]<1||D+a[4]>3||L+a[5]>3)continue;int i4=D+a[6],j4=L+a[7];if(i4<1||j4<1)continue;int lo=t.o+max(0,t.d-D)+max(0,t.l-L)+t.r;lo=max(lo,t.nd[(min(i4,3)-1)*3+min(j4,3)-1]+t.r4-a[3]);
        for(int mm=max(lo,fixed);mm<27;mm++){int A=max(0,1-a[0]),B=max(0,2-a[1]),C=max(0,max(2-a[2],(int)t.c1)-fixed),Eq=max(0,(int)t.c2);if(C>6||Eq>7)continue;e->f[D][L][mm]+=m.second*STR[A][B][C][Eq][mm-fixed];}}}auto*V=new SV();if(c==0)memset(V->w,0,sizeof V->w);int ns=0;for(auto&p:S)ns+=p.second;for(auto&e:E)for(int D=0;D<4;D++)for(int L=0;L<4;L++)for(int m=0;m<27;m++)if(e.f[D][L][m]){if(c==0){int z=m+D+L+ns-10;if(z<0||z>4||m>=MM)continue;for(int x=D+e.gd-1;x<3;x++)for(int y=L+e.gl-1;y<3;y++)V->w[x][y][z][D*4+L]+=e.f[D][L][m];}else{if(m+D+L+ns>26)continue;V->v.push_back({(signed char)D,(signed char)L,(signed char)e.gd,(signed char)e.gl,(signed char)m,e.f[D][L][m]});}}HS[k]=V;return *V;};
  vector<int> j(ty.size(),0),tid(ty.size());for(size_t i=0;i<ty.size();i++){auto it=TI.find(ty[i].first);if(it==TI.end())it=TI.emplace(ty[i].first,(int)TI.size()+1).first;tid[i]=it->second;if(tid[i]>1023){fprintf(stderr,"types\n");exit(1);}}
  static U acc[4][4][27][16];memset(acc,0,sizeof acc);vector<pair<GT,int>> Sw,Sb;while(true){Sw.clear();Sb.clear();double mu=1;unsigned __int128 kw=0,kb=0;int nw=0;for(size_t i=0;i<ty.size();i++){mu*=(double)Cb[ty[i].second][j[i]];nw+=j[i];if(j[i])Sw.push_back({ty[i].first,j[i]});if(ty[i].second-j[i])Sb.push_back({ty[i].first,ty[i].second-j[i]});for(int e=0;e<ty[i].second;e++)(e<j[i]?kw:kb)=(e<j[i]?kw:kb)<<10|tid[i];}
    const SV&Ew=side(Sw,kw,0,xw),&Eb=side(Sb,kb,1,xb);
    for(auto&b:Eb.v){int need=n-b.m-b.D-b.L,z=nw+need-10;if(need<0||z<0||z>4)continue;int cd=4-b.D-b.gd,cl=4-b.L-b.gl;if(cd<1||cl<1)continue;if(z==4&&b.D+b.gd==3&&b.L+b.gl==3)continue;/* no schedule */
      const U*w=Ew.w[min(cd,3)-1][min(cl,3)-1][z];U y=(U)mu*b.v;U*A=acc[b.D][b.L][need];for(int e=0;e<16;e++)A[e]+=y*w[e];}
    size_t i=0;while(i<ty.size()&&++j[i]>ty[i].second)j[i++]=0;if(i==ty.size())break;}
  for(int Db=0;Db<4;Db++)for(int Lb=0;Lb<4;Lb++)for(int need=0;need<27;need++)for(int Dw=0;Dw<4;Dw++)for(int Lw=0;Lw<4;Lw++){U v=acc[Db][Lb][need][Dw*4+Lw];int m=need-Dw-Lw;if(v&&m>=0&&m<MM&&Dw+Db<5&&Lw+Lb<5)q->v[m][Dw+Db][Lw+Lb]+=v*Cb[Dw+Db][Dw]*Cb[Lw+Lb][Lw];}
  H[key]=q;return *q;}
static double dmax=0,GROSS=0;/* sum of all positive and subtracted parts, times SC */
// sums over the skeletons with the same signature
struct Agg{Arr L,N,W,B;double big;Agg(){memset(this,0,sizeof *this);}};
static U dot(const QT&q,const Arr&v){U s=0;double d=0;for(int m=0;m<MM;m++)for(int D=0;D<5;D++)for(int L=0;L<5;L++)if(q.v[m][D][L]&&v[m][D][L]){d+=(double)q.v[m][D][L]*(double)v[m][D][L];s+=q.v[m][D][L]*v[m][D][L];}if(sizeof(U)==16&&d>2e38){fprintf(stderr,"overflow\n");exit(1);}dmax=max(dmax,d);return s;}
// Sd, Sl squares of the rest; zw[2], zb[2]: dark, light squares of the rest forbidden to white, black knights; nwin number of disjoint windows used; mult equal skeletons
static void addskel(Agg&A,int g,int Sd,int Sl,const int zw[2],const int zb[2],int nwin,unsigned mult){int n=25-g;const PT&p=placements(Sd,Sl,n,nwin);for(int m=0;m<MM;m++)for(int D=0;D<5;D++)for(int L=0;L<5;L++){A.L[m][D][L]+=p.L[m][D][L]*mult;A.N[m][D][L]+=p.N[m][D][L]*mult;}
  for(int c=0;c<2;c++){const int*z=c?zb:zw;Arr&T=c?A.B:A.W;for(int e=0;e<2;e++)if(z[e]){const PT&p1=placements(Sd-(e==0),Sl-(e==1),n-1,nwin);for(int m=0;m<MM;m++)for(int D=0;D<5;D++)for(int L=0;L<5;L++){int m1=m-(c==0);if(m1>=0)T[m][D][L]+=p1.Up[m1][D][L]*(unsigned)(z[e]*mult);}}}}
static U finish(const Sig&s,const Agg&A){U a=dot(qtensor(s,0,0),A.L),sub=0;/* windows whose letters could all be N: at least one white and one black letter N fixed */ sub+=dot(qtensor(s,1,1),A.N);sub+=dot(qtensor(s,1,0),A.W);sub+=dot(qtensor(s,0,1),A.B);GROSS+=(double)a+(double)sub;return a>sub?(a-sub)/SC:0;}
