// lower bound for the number of quiet members: reads vec_*.txt, sums exact label counts (double, relative error allowance).  usage: cnt id [maxsec]
#include <bits/stdc++.h>
using namespace std;typedef double D;static D C[70][70];static D F_[40];
struct Kap{int k[6];D g;};static vector<Kap> KP;
// tensor over Z: T[Fw][Fb][dw][db][lw][lb], Fw<=16,Fb<=16, bishops <=4 per colour
static inline int bi(int w,int b){static int t[5][5],in=0;if(!in){int n=0;for(int i=0;i<5;i++)for(int j=0;i+j<5;j++)t[i][j]=n++;in=1;}return t[w][b];}
static const int BN=15;static int BW[15],BB[15];
typedef vector<D> Ten;// index Fw,d,l for a fixed number n of men in Z (Fb = n - Fw - bishops)
static inline size_t tx(int fw,int d,int l){return ((size_t)fw*BN+d)*BN+l;}static const int TS=17*BN*BN;
static D multi(int n,int a,int b,int c,int d){if(a+b+c+d>n)return 0;return C[n][a]*C[n-a][b]*C[n-a-b][c]*C[n-a-b-c][d];}
static map<array<int,3>,Ten> TC;
static const Ten& plain(int zd,int zl,int n){auto it=TC.find({zd,zl,n});if(it!=TC.end())return it->second;Ten t(TS,0);if(n>=0&&zd>=0&&zl>=0)for(int d=0;d<BN;d++)for(int l=0;l<BN;l++){int r=n-BW[d]-BB[d]-BW[l]-BB[l];if(r<0)continue;for(int fw=max(0,r-16);fw<=min(16,r);fw++){int fb=r-fw;D s=0;for(int i=0;i<=fw;i++)for(int j=0;j<=fb;j++){D x=multi(zd,BW[d],BB[d],i,j);if(x==0)continue;s+=x*multi(zl,BW[l],BB[l],fw-i,fb-j);}t[tx(fw,d,l)]=s;}}return TC[{zd,zl,n}]=t;}
static D ckap(const int*k){D s=0;for(int i=0;i<=k[0];i++)for(int j=0;j<=k[1];j++)s+=multi(6,k[2],k[3],i,j)*multi(6,k[4],k[5],k[0]-i,k[1]-j);return s;}
static void addT(Ten&t,const int*k,const Ten&r,D w){for(int d=0;d<BN;d++){if(BW[d]+k[2]+BB[d]+k[3]>4)continue;int d2=bi(BW[d]+k[2],BB[d]+k[3]);for(int l=0;l<BN;l++){if(BW[l]+k[4]+BB[l]+k[5]>4)continue;int l2=bi(BW[l]+k[4],BB[l]+k[5]);for(int fw=0;fw+k[0]<=16;fw++){D x=r[tx(fw,d,l)];if(x!=0)t[tx(fw+k[0],d2,l2)]+=w*x;}}}}
// first: placements of n men in Z with an accepted window (weight = guaranteed share of good placements); second: upper bound for those whose accepted window holds no bishop
static map<array<int,4>,pair<Ten,Ten>> WC;static vector<Kap> K2;// K2: pairs of accepted windows, summed
static const pair<Ten,Ten>& wind(int zd,int zl,int nW,int n){auto it=WC.find({zd,zl,nW,n});if(it!=WC.end())return it->second;pair<Ten,Ten> p;p.first.assign(TS,0);p.second=p.first;
  if(n>=0&&zd>=6&&zl>=6){D two=(nW==2&&zd>=12&&zl>=12)?2:1;for(auto&K:KP){int m=0;for(int x:K.k)m+=x;if(n<m)continue;const Ten&r=plain(zd-6,zl-6,n-m);D w=two*ckap(K.k)*K.g;addT(p.first,K.k,r,w);if(K.k[2]+K.k[3]+K.k[4]+K.k[5]==0)addT(p.second,K.k,r,w);}
    if(two==2){if(K2.empty()){map<array<int,6>,D> q;for(auto&a:KP)for(auto&b:KP){array<int,6> s;for(int i=0;i<6;i++)s[i]=a.k[i]+b.k[i];if(s[2]+s[3]>4||s[4]+s[5]>4)continue;q[s]+=ckap(a.k)*ckap(b.k)*b.g;}for(auto&t:q){Kap z;copy(t.first.begin(),t.first.end(),z.k);z.g=t.second;K2.push_back(z);}}
      for(auto&K:K2){int m=0;for(int x:K.k)m+=x;if(n<m)continue;addT(p.first,K.k,plain(zd-12,zl-12,n-m),-K.g);}}}
  return WC[{zd,zl,nW,n}]=p;}
// strings over {Q,R,N}: length F, already q0 (cap 1), r0 (cap 2), n0, thresholds; pre: first letter is N
struct Th{int m,h,o;};static D Kf(int F,int q0,int r0,int n0,int fo,const Th&t,int zn){// zn knights in Z already contained in n0 (count for the thresholds)
  if(F<0||F+fo<7)return 0;D s=0;for(int q=0;q<=F;q++)for(int r=0;q+r<=F;r++){int n=F-q-r;if(q0+q<1||r0+r<2||n0+n<2||n0+n>6||F+zn<t.m+1||q+n+zn<t.h||q+r<t.o+1)continue;s+=C[F][q]*C[F-q][r];}return s;}
static void groups(const string&s,vector<array<int,3>>&g){stringstream a(s);string t;while(getline(a,t,',')){int x,n;if(sscanf(t.c_str(),"%d:%d",&x,&n)==2)g.push_back({x>>1,x&1,n});}}
// outside states: key = colour states.  sw=(q0,r0,n0) 42 values, fo_w, dwo,lwo ...
struct Om{int fw,fb,d,l,u;bool operator<(const Om&o)const{return tie(fw,fb,d,l,u)<tie(o.fw,o.fb,o.d,o.l,o.u);}};
typedef map<Om,vector<pair<int,D>>> Out;// for each omega: list of (sw*42+sb, count)
static int ss(int q,int r,int n){return (q*3+r)*7+n;}
static void outside(const vector<array<int,3>>&G,const vector<array<int,3>>&O,int extra,Out&out){typedef unsigned long long U;auto pk=[](int q,int r,int n,int f,int q2,int r2,int n2,int f2,int d,int l,int u)->U{return (((((((((((U)q*3+r)*7+n)*16+f)*2+q2)*3+r2)*7+n2)*16+f2)*15+d)*15+l)*16+u);};
  unordered_map<U,D> A,B;A[pk(0,0,0,0,0,0,0,0,0,0,0)]=1;auto un=[](U x,int*v){int b[11]={2,3,7,16,2,3,7,16,15,15,16};for(int i=10;i>=0;i--){v[i]=x%b[i];x/=b[i];}};
  auto step=[&](int mask,int col,bool opt){B.clear();for(auto&t:A){int v[11];un(t.first,v);if(opt)B[t.first]+=t.second;for(int c=0;c<2;c++)for(int k=0;k<4;k++)if(mask>>(c*4+k)&1){int w[11];copy(v,v+11,w);int*p=w+4*c;w[10]++;if(k==0)p[0]=1,p[3]++;else if(k==1)p[1]=min(2,p[1]+1),p[3]++;else if(k==3){if(p[2]==6)continue;p[2]++;p[3]++;}else{int&z=w[col?9:8];int x=BW[z]+(c==0),y=BB[z]+(c==1);if(x+y>4)continue;z=bi(x,y);}if(w[10]>15||p[3]>15)continue;B[pk(w[0],w[1],w[2],w[3],w[4],w[5],w[6],w[7],w[8],w[9],w[10])]+=t.second;}}swap(A,B);};
  for(auto&g:G)for(int i=0;i<g[2];i++)step(g[0],g[1],false);for(auto&g:O)for(int i=0;i<g[2];i++)step(g[0],g[1],true);if(extra==1)step(128,0,false);if(extra==2)step(8,0,false);
  for(auto&t:A){int v[11];un(t.first,v);out[{v[3],v[7],v[8],v[9],v[10]}].push_back({ss(v[0],v[1],v[2])*42+ss(v[4],v[5],v[6]),t.second});}}
int main(int c,char**v){for(int n=0;n<70;n++)for(int k=0;k<70;k++)C[n][k]=k>n?0:k==0||k==n?1:C[n-1][k-1]+C[n-1][k];{int n=0;for(int i=0;i<5;i++)for(int j=0;i+j<5;j++){BW[n]=i;BB[n]=j;n++;}}bi(0,0);{ifstream f("gamma.txt");Kap k;while(f>>k.k[0]>>k.k[1]>>k.k[2]>>k.k[3]>>k.k[4]>>k.k[5]>>k.g)KP.push_back(k);}
 string id=v[1];double lim=c>2?atof(v[2]):1e9;struct Vc{int zd,zl,x[4],nW;D w;};struct Gr{string g,o;Th t[2];vector<Vc> v;D wt=0;};map<string,Gr> M;ifstream f("vec_"+id+".txt");string l;D tw=0;while(getline(f,l)){istringstream s(l);string g,o;s>>g>>o;Vc x;Th t[2];s>>x.zd>>x.zl>>x.x[0]>>x.x[1]>>x.x[2]>>x.x[3]>>x.nW>>t[0].m>>t[1].m>>t[0].h>>t[1].h>>t[0].o>>t[1].o>>x.w;string k=g+"|"+o+"|";for(int i=0;i<2;i++)k+=to_string(t[i].m)+to_string(t[i].h)+to_string(t[i].o)+" ";auto&q=M[k];q.g=g;q.o=o;q.t[0]=t[0];q.t[1]=t[1];q.v.push_back(x);D a=x.w*pow(8,0)*exp2(0.0*x.zd);q.wt+=a;tw+=a;}
 vector<Gr*> L;for(auto&m:M)L.push_back(&m.second);
 D pos=0,neg=0,all=0;auto t0=clock();size_t done=0;D dw=0;for(auto*g:L){if((clock()-t0)/1e6>lim)break;done++;dw+=g->wt;vector<array<int,3>> G,O;groups(g->g,G);groups(g->o,O);
   for(int ex=0;ex<3;ex++){if(ex){bool need=false;for(auto&x:g->v)if(ex==1?x.x[0]+x.x[1]:x.x[2]+x.x[3])need=true;if(!need)continue;}static map<string,Out> OC;string ok=g->g+"|"+g->o+"|"+to_string(ex);if(OC.size()>60)OC.clear();auto oi=OC.find(ok);if(oi==OC.end()){oi=OC.emplace(ok,Out()).first;outside(G,O,ex,oi->second);}Out&out=oi->second;
     D KW[17][42],KB[17][42],KW1[17][42],KB1[17][42];int fow=-1,fob=-1;const Th&a=g->t[0],&b=g->t[1];
     map<int,array<array<vector<D>,16>,2>> cache;// K tables by fo
     typedef array<array<array<D,42>,17>,16> KT;static map<array<int,4>,pair<KT,KT>> KC;const KT*KA2[2],*KN1[2];for(int s=0;s<2;s++){int zn=(ex==1&&s==1)||(ex==2&&s==0);const Th&t=g->t[s];auto it=KC.find({t.m,t.h,t.o,zn});if(it==KC.end()){it=KC.emplace(array<int,4>{t.m,t.h,t.o,zn},pair<KT,KT>()).first;for(int fo=0;fo<16;fo++)for(int F=0;F<17;F++)for(int q=0;q<2;q++)for(int r=0;r<3;r++)for(int n=0;n<7;n++){it->second.first[fo][F][ss(q,r,n)]=Kf(F,q,r,n,fo,t,zn);D z=0;if(F>0&&n<6&&F+fo>=7){int F1=F-1,n0=n+1;for(int q1=0;q1<=F1;q1++)for(int r1=0;q1+r1<=F1;r1++){int n1=F1-q1-r1;if(q+q1<1||r+r1<2||n0+n1<2||n0+n1>6||F+zn<t.m+1||q1+n1+1+zn<t.h||q1+r1<t.o+1)continue;z+=C[F1][q1]*C[F1-q1][r1];}}it->second.second[fo][F][ss(q,r,n)]=z;}}KA2[s]=&it->second.first;KN1[s]=&it->second.second;}
     for(auto&om:out){const Om&w=om.first;int f2=26-w.u;int wo=w.fw+BW[w.d]+BW[w.l],bo=w.fb+BB[w.d]+BB[w.l],dt=BW[w.d]+BB[w.d],lt=BW[w.l]+BB[w.l];int fl=max({0,7-w.fw,11-wo-8}),fh=min(16,15-wo);if(fl>fh||f2<0)continue;auto hl=[&](int F){return max({0,7-w.fb,f2-F-(8-dt-lt)});};auto hh=[&](int F){return min(16,f2-F);};
        static D MA[17][17],MB[17][17];memset(MA,0,sizeof MA);memset(MB,0,sizeof MB);static D R1[17][42],R2[17][42];memset(R1,0,sizeof R1);memset(R2,0,sizeof R2);
        bool us[42]={};for(auto&e:om.second){int sw=e.first/42,sb=e.first%42;us[sb]=true;for(int F=fl;F<=fh;F++){R1[F][sb]+=e.second*(*KA2[0])[w.fw][F][sw];R2[F][sb]+=e.second*(*KN1[0])[w.fw][F][sw];}}int lu[42],nu=0;for(int i=0;i<42;i++)if(us[i])lu[nu++]=i;
        for(int F=fl;F<=fh;F++)for(int H=hl(F);H<=hh(F);H++){D s=0,z=0;for(int i=0;i<nu;i++){int sb=lu[i];s+=R1[F][sb]*(*KA2[1])[w.fb][H][sb];z+=R2[F][sb]*(*KN1[1])[w.fb][H][sb];}MA[F][H]=s;MB[F][H]=z;}
        // group vectors
        for(auto&x:g->v)for(int sc=0;sc<(ex?2:1);sc++){int zd=x.zd,zl=x.zl;D mult=x.w*2;/* both sides to move */if(ex){int k=x.x[(ex-1)*2+sc];if(!k)continue;mult*=k;(sc?zl:zd)--;}if(zd<6||zl<6)continue;const auto&T=wind(zd,zl,ex?x.nW:x.nW,f2);D s=0,z=0;
                      for(int d=0;d<BN;d++){if(BW[d]+BB[d]+dt>4||BW[d]+BW[w.d]<1||BB[d]+BB[w.d]<1)continue;for(int l=0;l<BN;l++){if(BW[l]+BB[l]+lt>4||BW[l]+BW[w.l]<1||BB[l]+BB[w.l]<1)continue;int r=f2-BW[d]-BB[d]-BW[l]-BB[l];for(int F=max(fl,r-16);F<=min(fh,r);F++){if(r-F<7-w.fb)break;int nw=wo+F+BW[d]+BW[l];if(nw<11||nw>15)continue;size_t i=tx(F,d,l);s+=T.first[i]*MA[F][r-F];z+=T.second[i]*MB[F][r-F];}}}
           if(!ex){pos+=mult*s;neg+=mult*z;}else neg+=mult*s;}}}}
 printf("%s groups %zu of %zu, weight share %.4f: positive %.12g negative %.12g result %.12g  time %.0f\n",id.c_str(),done,L.size(),dw/tw,pos,neg,pos-neg,(clock()-t0)/1e6);}
