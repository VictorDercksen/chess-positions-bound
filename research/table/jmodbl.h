// Joint transfer matrix: king lines and check status (dp3.h) x pawn states of K (pst.h).
// M = white = side that just moved, D = black. File by file, rank 0 upwards.
// Inside a file only the number of pawns is kept (register), plus the letters of pawns on distinguished squares; the colours of the
// other pawns are summed at the end of the file through the word groups. All work inside a file is independent for each pawn state p.
#pragma once
#include "pst.h"
#include "dray.h"
#include <immintrin.h>
static const long long PR[8]={281474976710597,281474976710591,281474976710567,281474976710563,281474976710509,281474976710491,281474976710467,281474976710423}; // primality and coprimality are checked in value.py
static __m512d VMP,VMPI; static double PD[8],PI_[8]; struct WV{__m512d w,wp;}; static std::vector<WV> WT; static std::map<double,int> WI;
static long long mulL(long long a,long long b,long long p){return (long long)((__int128)a*b%p);}
static double toMod(double w,long long p){long long k=0;while(w!=floor(w)){w*=2;k++;assert(k<60);}long long r=(long long)w%p,h=(p+1)/2;while(k--)r=mulL(r,h,p);if(r>p/2)r-=p;return (double)r;}
static void initP(){for(int i=0;i<8;i++)PD[i]=PR[i],PI_[i]=1/PD[i];VMP=_mm512_loadu_pd(PD);VMPI=_mm512_loadu_pd(PI_);}
static int widx(double w){auto it=WI.find(w);if(it!=WI.end())return it->second;double a[8],b[8];for(int i=0;i<8;i++)a[i]=toMod(w,PR[i]),b[i]=a[i]/PD[i];WT.push_back({_mm512_loadu_pd(a),_mm512_loadu_pd(b)});return WI[w]=WT.size()-1;}
static inline __m512d redv(__m512d x){__m512d q=_mm512_roundscale_pd(_mm512_mul_pd(x,VMPI),0);return _mm512_fnmadd_pd(q,VMP,x);}
static inline __m512d mulv(__m512d x,__m512d w,__m512d wp){__m512d h=_mm512_mul_pd(x,w),l=_mm512_fmsub_pd(x,w,h),q=_mm512_roundscale_pd(_mm512_mul_pd(x,wp),0);return _mm512_add_pd(_mm512_fnmadd_pd(q,VMP,h),l);}

struct Wt{double o,g,h;};
enum{S0,SP,SO,SG,SN,DNO,DNG,DOG3,DOG4,DOO,DGG,NFIN,NST=NFIN+26};
static const int LD[8][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{1,-1},{-1,1},{-1,-1}};
static const int NDx[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
struct AFree{void operator()(double*p)const{free(p);}};
typedef unique_ptr<double,AFree> Buf;
struct JDP{int F,R,DK,W;bool dbl;PS&ps;int rshift=0;bool epmode=false,onlyDbl=false,freeM=false;int merge=0;bool blind=true;double ck=1;double rk[3]={.5,.5,18/64.}; // merge 1: one table for all statuses, a checker R/Q, B/Q, N has the factor rk. merge 2: the same but a knight checker keeps its own status SN
  // freeM: no condition and no weights for men of M (K count without L1)
 map<int,int> force;Wt wD,wM;
 vector<vector<int>> off;vector<int> nrow; // off[d][p] row offset
 vector<vector<array<signed char,8>>> Rk; // Rk[d][p][k]: largest m with k pawns already in the file
 double rowops=0,bops=0;long long nprog=0,nbprog=0;int maxslots=0,maxbd=0;
 struct St{int kmr,kmv,kdr,kdv,st,ep,reg;};
 vector<string> regs;map<string,int> rid;vector<vector<pair<int,int>>> rl; // register -> (word group, multiplicity)
 int reg(const string&s){auto it=rid.find(s);if(it!=rid.end())return it->second;int i=regs.size();rid[s]=i;regs.push_back(s);map<int,int>c;int n=s.size();
  for(int x=0;x<1<<n;x++){bool ok=true;for(int j=0;j<n&&ok;j++){int w=x>>(n-1-j)&1;if((s[j]=='P'&&!w)||(s[j]=='p'&&w))ok=false;}if(ok)c[ps.wgOf[(1<<n)|x]]++;}rl.push_back({c.begin(),c.end()});return i;}
 JDP(int F,int R,int DK,bool dbl,PS&ps):F(F),R(R),DK(DK),W(max(2,DK)),dbl(dbl),ps(ps){
  vector<int> klen(ps.wg.size());for(int x=1;x<128;x++)klen[ps.wgOf[x]]=31-__builtin_clz(x);
  for(int d=0;d<=8;d++){vector<int>o;int n=0;for(auto&s:ps.st[d]){o.push_back(n);n+=s.mm+1;}off.push_back(o);nrow.push_back(n);}
  Rk.resize(8);for(int d=0;d<8;d++)for(auto&t:ps.tr[d]){array<signed char,8>a;a.fill(-1);for(size_t g=0;g<t.size();g++)if(t[g]>=0){int k=klen[g];for(int j=0;j<=k;j++)a[j]=max<int>(a[j],ps.st[d+1][t[g]].mm);}Rk[d].push_back(a);}
  reg("");}
 static uint64_t key(const St&s){return ((((((((((uint64_t)s.kmr<<1|s.kmv)<<3)|s.kdr)<<1|s.kdv)*64+s.st)*8)+s.ep)<<16)|s.reg);}
 typedef map<uint64_t,pair<St,Buf>> Bd; // boundary vectors
 double* get(Bd&b,const St&s,int d){auto it=b.find(key(s));if(it==b.end()){size_t z=(size_t)(nrow[d]+4)*128;double*p=(double*)aligned_alloc(64,z);memset(p,0,z);it=b.emplace(key(s),make_pair(s,Buf(p))).first;maxbd=max(maxbd,(int)b.size());}return it->second.second.get();}
 void addTo(Bd&dst,const Bd&src,int d){for(auto&e:src){double*q=get(dst,e.second.first,d);const double*a=e.second.second.get();size_t n=(size_t)nrow[d]*16;for(size_t i=0;i<n;i+=16)_mm512_store_pd(q+i,redv(_mm512_add_pd(_mm512_load_pd(q+i),_mm512_load_pd(a+i))));}}
 static Item item(int i,char L){if(i<16)return {0,LD[i&7][0],LD[i&7][1],i>=8,L};if(i<24)return {1,NDx[i-16][0],NDx[i-16][1],false,'N'};return {2,i==24?-1:1,-1,false,'P'};}
 int canon[26];int comp[26][26];bool useful[26];
 void setcomp(int f,int r){for(int i=0;i<26;i++)for(int j=0;j<26;j++){comp[i][j]=-1;if(!dbl||i==j)continue;if(i>=16&&j>=16)continue;if(i<16&&j<16&&(i&7)==(j&7))continue;
   auto let=[&](int k)->string{return k>=24?"P":k>=16?"N":(k&7)<4?"RQ":"BQ";};bool any=false,qq=false;for(char x:let(i))for(char y:let(j))if(okDouble(f,r,item(i,x),item(j,y))){any=true;if(x=='Q'&&y=='Q')qq=true;}
   if(!any)continue;auto cl=[&](int k){return k>=24?3:k>=16?2:(k&7)<4?0:1;};int a=cl(i),b=cl(j);if(a>b)swap(a,b);
   comp[i][j]=b==3?(a==0?SO:SG):b==2?(a==0?DNO:DNG):a!=b?(qq?DOG4:DOG3):a==0?DOO:DGG;}
  for(int i=0;i<26;i++){canon[i]=i;for(int j=0;j<i;j++)if(!memcmp(comp[i],comp[j],sizeof comp[i])){canon[i]=j;break;}}
  for(int i=0;i<26;i++){useful[i]=false;for(int j=0;j<26;j++)useful[i]|=comp[i][j]>=0;}}
 static St start(){return {0,0,0,0,S0,0,0};}
 // one file. kdf<0: the other king is not in reach (before or after its window). last: the window of kd ends with this file.
 void sweep(int f,int kmf,int kmr,int kdf,int kdr,bool last,const Bd&in,Bd&out){
  struct Op{int src,dst,ty;int wi;bool one;};struct Sq{vector<Op> op;vector<int> k;vector<int> first,mid;int n;};
  vector<Sq> prog(R);vector<pair<St,const double*>> init;bool hd=kdf>=0;
  for(auto&e:in){St s=e.second.first;const double*p=e.second.second.get();s.reg=0;if(epmode){if(s.ep==1)s.ep=2;else if(s.ep==3)s.ep=4;}init.push_back({s,p});if(epmode&&s.ep==0&&f<F-1){s.ep=3;init.push_back({s,p});}}
  if(init.empty())return;
  vector<St> cur,nx;unordered_map<uint64_t,int> id;for(auto&x:init)cur.push_back(x.first);
  int r=0;vector<Op>*ops=nullptr;
  auto emit=[&](St s,int src,int ty,double w){if(r==R-1)s.kmv=s.kdv=0;auto it=id.emplace(key(s),(int)nx.size());if(it.second)nx.push_back(s);ops->push_back({src,it.first->second,ty,widx(w),w==1});};
  typedef vector<pair<St,double>> Br;
  auto see=[&](Br&v,int it){int n=v.size();bool pw=it>=24;if(blind){double z=pw?ck:it>=16?wM.h:(it&7)<4?wM.o:wM.g;for(auto&q:v)q.second*=z;return;}double nw=pw?0:it>=16?wM.h:(it&7)<4?wM.o:wM.g;Br o;
   for(int i=0;i<n;i++){St s=v[i].first;double w=v[i].second;if(nw!=0)o.push_back({s,w*nw});
    if(s.st==S0){St q=s;if(merge==2&&!pw&&it>=16){q.st=SN;o.push_back({q,w});}else if(merge){q.st=SP;o.push_back({q,pw?w:w*rk[it>=16?2:(it&7)<4?0:1]});}else if(!onlyDbl){q.st=pw?SP:it>=16?SN:(it&7)<4?SO:SG;o.push_back({q,w});}if(useful[it]){q.st=NFIN+canon[it];o.push_back({q,w});}}
    else if(s.st>=NFIN&&comp[s.st-NFIN][it]>=0){St q=s;q.st=comp[s.st-NFIN][it];o.push_back({q,w});}}
   v.swap(o);};
  auto lineIdx=[&](int dx,int dy){for(int i=0;i<8;i++)if(LD[i][0]==dx&&LD[i][1]==dy)return i;return -1;};
  auto sg=[](int x){return (x>0)-(x<0);};
  for(r=0;r<R;r++){ops=&prog[r].op;nx.clear();id.clear();
   auto rayi=[&](int kf,int kr){if(f==kf)return -1;int a=abs(f-kf),b=r-kr;return b==a?0:b==0?1:b==-a?2:-1;};
   int im=rayi(kmf,kmr),idd=hd?rayi(kdf,kdr):-1;int ddd=hd?max(abs(f-kdf),abs(r-kdr)):99;
   bool nm=abs(f-kmf)*abs(r-kmr)==2;int nd=-1;if(hd)for(int i=0;i<8;i++)if(f-kdf==NDx[i][0]&&r-kdr==NDx[i][1])nd=i;
   bool pawnok=r>0&&r<R-1;bool leftm=f<kmf,leftd=hd&&f<kdf;bool atkm=f==kmf&&r==kmr,atkd=hd&&f==kdf&&r==kdr;
   int li=hd&&(idd>=0||f==kdf)&&ddd>0?lineIdx(sg(f-kdf),sg(r-kdr))+(ddd>1?8:0):-1;
   bool noBlackPawn=abs(f-kmf)==1&&r==kmr+1; bool whiteChecks=hd&&!freeM&&abs(f-kdf)==1&&r==kdr-1;
   for(int src=0;src<(int)cur.size();src++){const St s0=cur[src];
    if((atkm||atkd)&&((r>=1&&r<=3&&(s0.ep==2||s0.ep==3))||(r==3&&s0.ep==4)))continue;
    if(atkm){double w=1;if(s0.kmr&1)w*=wD.g;if(s0.kmr&2)w*=wD.o;if(s0.kmr&4)w*=wD.g;if(s0.kmv)w*=wD.o;St s=s0;s.kmr=0;s.kmv=1;if(idd>=0)s.kdr&=~(1<<idd);if(hd&&f==kdf)s.kdv=0;emit(s,src,0,w);continue;}
    if(atkd){St s=s0;s.kdr=0;s.kdv=1;if(im>=0)s.kmr&=~(1<<im);if(f==kmf)s.kmv=0;Br v{{s,1.}};
      if(s0.kdr&1)see(v,8+lineIdx(-1,1));if(s0.kdr&2)see(v,8+lineIdx(-1,0));if(s0.kdr&4)see(v,8+lineIdx(-1,-1));if(s0.kdv)see(v,8+lineIdx(0,-1));
      for(auto&q:v)emit(q.first,src,0,q.second);continue;}
    auto kmA=[&](St&s,bool man,bool Doff,double&w){
      if(im>=0){int b=1<<im;if(leftm){if(man)s.kmr=Doff?s.kmr|b:s.kmr&~b;}else if((s.kmr&b)&&man){s.kmr&=~b;if(Doff)w*=im==1?wD.o:wD.g;}}
      if(f==kmf){if(r<kmr){if(man)s.kmv=Doff;}else if(s.kmv&&man){s.kmv=0;if(Doff)w*=wD.o;}}
      if(nm&&Doff)w*=wD.h;};
    auto kdA=[&](St&s,bool man,bool Moff)->int{ if(!hd||freeM)return -1;
      if(li>=0&&ddd<=DK){bool out_;
        if(f==kdf){if(r<kdr){if(man)s.kdv=Moff&&ddd>1;return (Moff&&ddd==1)?li:-1;}if(!s.kdv)return -1;out_=man||ddd==DK;if(out_)s.kdv=0;return Moff?li:-1;}
        int b=1<<idd;if(leftd){if(man)s.kdr=(Moff&&ddd>1)?s.kdr|b:s.kdr&~b;return (Moff&&ddd==1)?li:-1;}
        if(!(s.kdr&b))return -1;out_=man||ddd==DK;if(out_)s.kdr&=~b;return Moff?li:-1;}
      if(nd>=0&&Moff)return 16+nd;return -1;};
    auto fo=force.find(f*R+r);if(fo!=force.end()){St s=s0;double w=1;kmA(s,true,false,w);kdA(s,true,false);emit(s,src,fo->second==1?1:2,1.);continue;}
    bool pat=s0.ep==2||s0.ep==3; bool needE=pat&&(r==1||r==2),needP=pat&&r==3,needp=s0.ep==4&&r==3;
    if(!needP&&!needp){St s=s0;double w=1;kmA(s,false,false,w);kdA(s,false,false);emit(s,src,0,1.);}
    if(needE)continue;
    if(pawnok){St s=s0;double w=1;kmA(s,true,false,w);kdA(s,true,false);const string rg=regs[s0.reg];
      bool plain=!needP&&!needp&&!noBlackPawn&&!whiteChecks;
      if(plain){s.reg=reg(rg+"?");emit(s,src,0,1.);}
      else{ if(!needp){St q=s;q.reg=reg(rg+"P");if(needP&&s0.ep==2)q.ep=5;Br v{{q,1.}};if(whiteChecks)see(v,f<kdf?24:25);for(auto&z:v)emit(z.first,src,0,z.second);}
        if(!needP&&!noBlackPawn){St q=s;q.reg=reg(rg+"p");if(needp)q.ep=5;emit(q,src,0,1.);}}
      if(!needP&&!needp&&!noBlackPawn&&epmode&&s0.ep==0&&r==3&&f<F-1){St q=s;q.reg=reg(rg+"p");q.ep=1;emit(q,src,0,1.);}}
    if(needP||needp)continue;
    {St s=s0;double w=1;kmA(s,true,blind,w);int c=kdA(s,true,true);Br v{{s,w}};if(c>=0)see(v,c);for(auto&q:v)emit(q.first,src,1,q.second);}
    if(!blind){St s=s0;double w=1;kmA(s,true,true,w);kdA(s,true,false);emit(s,src,2,w);}
   }
   Sq&P=prog[r];P.n=nx.size();for(auto&s:nx)P.k.push_back(regs[s.reg].size());
   stable_sort(P.op.begin(),P.op.end(),[](const Op&a,const Op&b){return a.dst!=b.dst?a.dst<b.dst:a.ty<b.ty;});
   P.first.assign(P.n+1,0);for(auto&o:P.op)P.first[o.dst+1]++;for(int i=0;i<P.n;i++)P.first[i+1]+=P.first[i];
   nprog+=P.op.size();maxslots=max(maxslots,P.n);cur.swap(nx);}
  // exits
  struct Ex{int slot,reg;double*dst;};vector<Ex> ex;int nf=f+1;
  for(int i=0;i<(int)cur.size();i++){St s=cur[i];int rg=s.reg;s.reg=0;s.kmv=s.kdv=0;
   auto offb=[&](int kf,int kr){int a=nf-kf,q=0;if(a>0){if(kr+a>=R)q|=1;if(kr-a<0)q|=4;}return q;};
   if(nf>kmf){if(nf==kmf+1)s.kmr=7;s.kmr&=~offb(kmf,kmr);}
   if(hd){if(nf>kdf){if(nf==kdf+1)s.kdr=7;s.kdr&=~offb(kdf,kdr);if(nf-kdf>DK)s.kdr=0;}if(last){s.kdr=0;if(merge&&s.st==SP)s.st=S0;if(s.st>=NFIN||(onlyDbl&&s.st==S0))continue;}}
   if(nf==F){s.kmr=0;if(epmode&&s.ep!=5)continue;}
   if(s.ep==2||(s.ep==4))continue; ex.push_back({i,rg,get(out,s,f+1)});nbprog+=rl[rg].size();}
  size_t mx=0;for(auto&P:prog)mx=max(mx,(size_t)P.n);static double*A=nullptr,*B=nullptr;static size_t capz=0;if(mx>capz){free(A);free(B);A=(double*)aligned_alloc(64,mx*4096);B=(double*)aligned_alloc(64,mx*4096);capz=mx;}
  vector<const double*> sp(max(mx,init.size()));vector<int> srows(max(mx,init.size()));
  int np=ps.st[f].size();
  for(int p=0;p<np;p++){auto&rk=Rk[f][p];int mm0=ps.st[f][p].mm;
   for(size_t i=0;i<init.size();i++)sp[i]=init[i].second+(size_t)off[f][p]*16,srows[i]=mm0;
   double*N=A,*O=B;
   for(int r=0;r<R;r++){Sq&P=prog[r];const Op*op=P.op.data();
    for(int d=0;d<P.n;d++){int rm=rk[P.k[d]];double*q=N+(size_t)d*512;int a=P.first[d],b=P.first[d+1];if(rm<0)continue;rowops+=(rm+1)*(b-a);int a1=a;while(a1<b&&op[a1].ty==0)a1++;int a2=a1;while(a2<b&&op[a2].ty==1)a2++;
     assert(a2==b);for(int m=0;m<=rm;m++){__m512d x0=_mm512_setzero_pd();int cnt=0;
      auto ac=[&](const Op&o,const double*z){__m512d a0=_mm512_loadu_pd(z);if(!o.one)a0=mulv(a0,WT[o.wi].w,WT[o.wi].wp);x0=_mm512_add_pd(x0,a0);if(++cnt%8==0)x0=redv(x0);};
      for(int i=a;i<a1;i++)ac(op[i],sp[op[i].src]+m*16);
      if(m)for(int i=a1;i<a2;i++)ac(op[i],sp[op[i].src]+(m-1)*16);
      _mm512_store_pd(q+m*16,redv(x0));}}
    for(int d=0;d<P.n;d++)sp[d]=N+(size_t)d*512;swap(N,O);}
   const vector<int>&tr=ps.tr[f][p];
   for(auto&e:ex){const double*s=sp[e.slot];for(auto&g:rl[e.reg]){int t=tr[g.first];if(t<0)continue;double*q=e.dst+(size_t)off[f+1][t]*16;int rm=ps.st[f+1][t].mm;__m512d c=_mm512_set1_pd((double)g.second);bops+=rm+1;
      for(int m=0;m<=rm;m++)_mm512_store_pd(q+m*16,redv(_mm512_fmadd_pd(c,_mm512_loadu_pd(s+m*16),_mm512_load_pd(q+m*16))));}}
  }}
 // all positions of kd in the list, king of M fixed. result: res[status][row*16+d]
 typedef vector<vector<double>> Res;
 void runKm(int kmf,int kmr,const vector<pair<int,int>>&kds,Res&res){
  vector<vector<pair<int,int>>> byf(F);int maxstart=0;for(auto&k:kds)if(max(abs(k.first-kmf),abs(k.second-kmr))>1){byf[k.first].push_back(k);maxstart=max(maxstart,max(0,k.first-W));}
  vector<Bd> pre(maxstart+1);{double*p=get(pre[0],start(),0);for(int i=0;i<8;i++)p[i]=1;}
  for(int f=0;f<maxstart;f++)sweep(f,kmf,kmr,-1,-1,false,pre[f],pre[f+1]);
  Bd done;int dd=-1; // done is at depth dd
  auto adv=[&](int to){while(dd>=0&&dd<to){Bd n;sweep(dd,kmf,kmr,-1,-1,false,done,n);done.swap(n);dd++;}};
  for(int kf=0;kf<F;kf++)if(byf[kf].size()){int a=max(0,kf-W),b=min(F-1,kf+W);if(dd<0)dd=b+1;else adv(b+1);
   for(auto&k:byf[kf]){setcomp(k.first,k.second+rshift);Bd c,n;for(int f=a;f<=b;f++){sweep(f,kmf,kmr,k.first,k.second,f==b,f==a?pre[a]:c,n);c.swap(n);n.clear();}addTo(done,c,b+1);}}
  adv(F);
  if(res.empty())res.assign(NFIN,vector<double>((size_t)nrow[8]*16,0.));
  for(auto&e:done){const St&s=e.second.first;const double*a=e.second.second.get();
   for(int p=0;p<(int)ps.st[F].size();p++){int q=p;for(int d=F;d<8&&q>=0;d++)q=ps.tr[d][q][ps.wgOf[1]];if(q<0)continue;for(int m=0;m<=ps.st[8][q].mm;m++)for(int d=0;d<16;d++)res[s.st][(size_t)(off[8][q]+m)*16+d]=d<8?remainder(res[s.st][(size_t)(off[8][q]+m)*16+d]+a[(size_t)(off[F][p]+m)*16+d],PD[d]):0;}}
 }
};
