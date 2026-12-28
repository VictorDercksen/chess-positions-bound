// ./fam mode m1 m2   (m = type of a protected man, -1 none). Families F_M and all checks by shares.
#include "fam.hpp"
#include <ctime>
Fam*Fp; int m1,m2; 
#define F (*Fp)
struct SF{int s,f;}; // strip multiset with flags
vector<SF> SFv; // all consistent (S,f)
int flcnt(int f,int t){return ((f&1)&&m1==t)+((f&2)&&m2==t);}
bool cons(u32 v,int f){ for(int t=0;t<8;t++)if(flcnt(f,t)>(int)((v>>(4*t))&15))return false; return true;}
int main(int ac,char**av){ int mode=atoi(av[1]); m1=atoi(av[2]);m2=atoi(av[3]); Fam FF_(mode); Fp=&FF_; int nt=F.T.t.size(),nc=F.nc; int Mall=(m1>=0?1:0)|(m2>=0?2:0); clock_t t0=clock();
  for(int s=0;s<165;s++)for(int f=0;f<4;f++)if(!(f&~Mall)&&cons(F.Sv[s],f))SFv.push_back({s,f});
  vector<char> in((size_t)nt*nc*4,0); auto IN=[&](int ty,int c,int f)->char&{return in[((size_t)ty*nc+c)*4+f];};
  vector<char> H((size_t)nc*165); for(int c=0;c<nc;c++)for(int s=0;s<165;s++)H[c*165+s]=Fam::H1(F.C.v[c]+F.Sv[s]);
  vector<char> CF((size_t)nc*4); for(int c=0;c<nc;c++)for(int f=0;f<4;f++)CF[c*4+f]=!(f&~Mall)&&cons(F.C.v[c],f);
  // sublists: unflagged remainder consistent
  auto lf=[&](int c,int f,SF L){ // L flags subset of f, unflagged men of L available
     if(L.f&~f)return false; for(int t=0;t<8;t++){int lt=(F.Sv[L.s]>>(4*t))&15; if(!lt)continue; int ct=(F.C.v[c]>>(4*t))&15; if(lt-flcnt(L.f,t)>ct-flcnt(f,t))return false;} return true; };
  vector<vector<SF>> LL((size_t)nc*4); for(int c=0;c<nc;c++)for(int f=0;f<4;f++)if(CF[c*4+f])for(auto L:SFv)if(F.sub(c,L.s)>=0&&lf(c,f,L))LL[c*4+f].push_back(L);
  for(int ty=0;ty<nt;ty++)for(int c=0;c<nc;c++)for(int f=0;f<4;f++)if(CF[c*4+f]&&F.hm(ty,c))IN(ty,c,f)=1;
  vector<char> all0=in; set<array<int,8>> AU; {Types T1;set<LP>P1;enumtypes(T1,P1,5);for(auto&l:P1){auto a=T1.t[l.p],b=T1.t[l.q];AU.insert({a.mw,a.mb,a.c0,l.sp,b.mw,b.mb,b.c0,l.sq});}} auto inau=[&](const LP&l){auto a=F.T.t[l.p],b=F.T.t[l.q];return AU.count({a.mw,a.mb,a.c0,l.sp,b.mw,b.mb,b.c0,l.sq})>0;}; u64 fa5=0,ca5=0; map<string,u64> kinds;
  // candidates of L for (type,side,c,f), best share first
  struct CL{int s,f,mx,N;}; auto cand=[&](int p,int sp,int c,int f,vector<CL>&o){o.clear();for(auto L:LL[c*4+f]){EE&e=F.e(p,sp,c,L.s);if(e.N&&e.mx)o.push_back({L.s,L.f,e.mx,e.N});} sort(o.begin(),o.end(),[](const CL&a,const CL&b){return (u64)a.mx*b.N>(u64)b.mx*a.N;});};
  // step into family X
  auto step=[&](const vector<char>&X,const LP&l,int c,int f,const vector<CL>&o,int A,int fa)->int{ for(auto&L:o){int c1=F.add(F.sub(c,L.s),A);if(c1<0)continue;int f1=(f&~L.f)|fa; if(!X[((size_t)l.q*nc+c1)*4+f1])continue; EE&e=F.e(l.q,l.sq,c1,A); if(e.N!=L.N){printf("N mismatch\n");exit(1);} if(L.mx+e.mn>e.N)return c1*4+f1;} return -1;};
  auto closure=[&](vector<char>&X,const char*nm){ int sw=0; while(1){ size_t rem=0; vector<CL> o; for(auto&l:F.P)for(int c=0;c<nc;c++)for(int f=0;f<4;f++)if(X[((size_t)l.p*nc+c)*4+f]){ cand(l.p,l.sp,c,f,o); bool ok=true; for(auto A:SFv){ if(A.f&f||!H[c*165+A.s]||!F.okS[l.q*2+l.sq][A.s])continue; if(step(X,l,c,f,o,A.s,A.f)<0){ok=false;break;} } if(!ok){X[((size_t)l.p*nc+c)*4+f]=0;rem++;} } printf("%s sweep %d removed %zu (%.0fs)\n",nm,++sw,rem,(double)(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout); if(!rem)break; } };
  {char g[99];sprintf(g,"t/F_%d_%d_%d.bin",mode,m1,m2);FILE*h=fopen(g,"rb");if(!h||fread(in.data(),1,in.size(),h)!=in.size())exit(1);fclose(h);}
  { size_t a[7]={0},b[7]={0}; for(int ty=0;ty<nt;ty++)for(int c=0;c<nc;c++)for(int f=0;f<4;f++){int s=sz(F.C.v[c]); if(CF[c*4+f])a[s]++; b[s]+=IN(ty,c,f);} for(int s=2;s<=6;s++)printf("size %d: in family %zu of %zu (%.3f%%)\n",s,b[s],a[s],100.0*b[s]/a[s]); }
  // spare man
  auto spare=[&](int c,int f,int lam){ u32 v=F.C.v[c]; for(int t=0;t<8;t++){int k=t&3; if(k==1&&lam!=0)continue; if(k==2&&lam!=1)continue; if((int)((v>>(4*t))&15)-flcnt(f,t)<1)continue; if(haspair(v-(1u<<(4*t))))return true;} return false;};
  vector<char> SP((size_t)nc*8,0); for(int c=0;c<nc;c++)for(int f=0;f<4;f++)if(CF[c*4+f])for(int lam=0;lam<2;lam++)SP[(c*4+f)*2+lam]=spare(c,f,lam);
  vector<char> S[2]; for(int lam=0;lam<2;lam++){ S[lam]=in; size_t a=0,b=0; for(int ty=0;ty<nt;ty++)for(int c=0;c<nc;c++)for(int f=0;f<4;f++){char&x=S[lam][((size_t)ty*nc+c)*4+f]; if(x&&!SP[(c*4+f)*2+lam])x=0; a+=x;}  for(char x:S[lam])b+=x; printf("S_%s: %zu contents, lost in the closure %zu\n",lam?"light":"dark",a,a-b); }
  
  // ENTER
  u64 ec=0,ef=0; if(0){ vector<CL> o; for(auto&l:F.P)for(int c=0;c<nc;c++)for(int f=0;f<4;f++)if(IN(l.p,c,f)){ cand(l.p,l.sp,c,f,o); for(auto A:SFv){ if(A.f&f||!H[c*165+A.s]||!F.okS[l.q*2+l.sq][A.s])continue; for(int lam=0;lam<2;lam++){ bool fit=false; for(int t=0;t<8;t++){int k=t&3;if((k==1&&lam)||(k==2&&!lam))continue; if((int)((F.Sv[A.s]>>(4*t))&15)-flcnt(A.f,t)>0)fit=true;} if(!fit)continue; ec++; if(step(S[lam],l,c,f,o,A.s,A.f)<0){ if(ef++<10)printf("ENTER fail p%d q%d c%08x f%d A%08x fa%d lam%d\n",l.p,l.q,F.C.v[c],f,F.Sv[A.s],A.f,lam);} } } } }
  printf("ENTER cases %llu failures %llu (%.0fs)\n",(unsigned long long)ec,(unsigned long long)ef,(double)(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);
  // arrangements of (S,f) on the end row of type q side sq: list of (men code, flag code)
  struct Ar{int t[3];int fl[3];}; auto arr=[&](int q,int sq,int S,int f){ vector<Ar> r; for(int code=0;code<729;code++){Ar a;int x=code;u32 v=0;bool ok=true;for(int j=0;j<3;j++){a.t[j]=x%9-1;x/=9;a.fl[j]=0;if(a.t[j]>=0){v+=1u<<(4*a.t[j]);if(!F.fits(q,(sq?9:0)+j,a.t[j]))ok=false;}} if(!ok||v!=F.Sv[S])continue; // place the flags
        int p1=(f&1)?3:1,p2=(f&2)?3:1; for(int i=0;i<p1;i++)for(int k=0;k<p2;k++){Ar b=a;if(f&1){if(a.t[i]!=m1)continue;b.fl[i]|=1;} if(f&2){if(a.t[k]!=m2||((f&1)&&i==k))continue;b.fl[k]|=2;} r.push_back(b);} } return r;};
  // objective bits for return trips. PARK bit (T,m): at least m men on unmasked cells of T and no protected man on T
  auto obits=[&](int q,int sq,int kind){ vector<u32> r(165*4,0); int um=0;for(int j=0;j<3;j++){int cell=(sq?9:0)+j;if(!((F.T.t[q].mw|F.T.t[q].mb)>>cell&1))um|=1<<j;} for(auto A:SFv)if(F.okS[q*2+sq][A.s])for(auto&a:arr(q,sq,A.s,A.f))for(int T=1;T<8;T++){int b=0,m=0,n=0;for(int j=0;j<3;j++)if(T>>j&1){if(a.t[j]>=0){n++;if(um>>j&1)b++;}if(a.fl[j])m++;} 
         if(kind==0){ if(m==0)for(int k=1;k<=b;k++)r[A.s*4+A.f]|=1u<<((T-1)*3+k-1);} // PARK
         if(kind==1){ for(int k=m;k<=1;k++)r[A.s*4+A.f]|=1u<<((T-1)*3+k);} // FETCH: at most k protected men on T
         if(kind==2){ if(m==0)for(int k=n;k<=2;k++)r[A.s*4+A.f]|=1u<<((T-1)*3+k);} // SHRINK: at most k men on T, none protected
       } return r;};
  // return trip: all objective bits that can be reached (stop when need is satisfied)
  vector<CL> o2; auto trip=[&](const LP&l,int c,int f,const vector<CL>&o,int A,int fa,const vector<u32>&ob,u32 need,const vector<char>&target)->u32{ u32 got=0; for(auto&L:o){int c1=F.add(F.sub(c,L.s),A);if(c1<0||!F.hm(l.q,c1))continue;int f1=(f&~L.f)|fa; EE&e=F.e(l.q,l.sq,c1,A); if(L.mx+e.mn<=e.N)continue; 
        for(auto B:LL[c1*4+f1]){ u32 bb=ob[B.s*4+B.f]&need&~got; if(!bb)continue; EE&x=F.e(l.q,l.sq,c1,B.s); if(!x.N||!x.mn)continue; int c2=F.add(F.sub(c1,B.s),L.s); if(c2<0)continue; int f2=(f1&~B.f)|L.f; if(!target[((size_t)l.p*nc+c2)*4+f2])continue; EE&y=F.e(l.p,l.sp,c2,L.s); if(x.mn+y.mn>x.N){got|=bb;if((got&need)==need)return got;} } } return got;};
  map<array<int,3>,vector<u32>> obm; auto OB=[&](int q,int sq,int k)->vector<u32>&{auto it=obm.find({q,sq,k});if(it!=obm.end())return it->second;return obm[{q,sq,k}]=obits(q,sq,k);};
  // PARK
  if(0){ u64 pc=0,pf=0; vector<CL> o; for(auto&l:F.P){ auto&ob=OB(l.q,l.sq,0); // needs per (A,fa,lam)
      vector<array<u32,2>> nd(SFv.size(),{0,0}); vector<array<int,2>> cnt(SFv.size(),{0,0}); for(size_t i=0;i<SFv.size();i++)if(F.okS[l.q*2+l.sq][SFv[i].s])for(auto&a:arr(l.q,l.sq,SFv[i].s,SFv[i].f))for(int T=1;T<8;T++){bool m=false;int b=0;int fr[2]={0,0};for(int j=0;j<3;j++)if(T>>j&1){int cell=(l.sq?9:0)+j;bool u=!((F.T.t[l.q].mw|F.T.t[l.q].mb)>>cell&1);if(a.fl[j])m=true;if(a.t[j]>=0&&u)b++;if(a.t[j]<0&&u)fr[F.cellcol(l.q,cell)]=1;} if(m)continue; for(int lam=0;lam<2;lam++)if(fr[lam]){nd[i][lam]|=1u<<((T-1)*3+b);cnt[i][lam]++;}}
      for(int c=0;c<nc;c++)for(int f=0;f<4;f++){ if(!IN(l.p,c,f))continue; bool sd=S[0][((size_t)l.p*nc+c)*4+f],sL=S[1][((size_t)l.p*nc+c)*4+f]; if(!sd&&!sL)continue; cand(l.p,l.sp,c,f,o); for(size_t i=0;i<SFv.size();i++){auto A=SFv[i]; if(A.f&f||!H[c*165+A.s])continue; u32 need=(sd?nd[i][0]:0)|(sL?nd[i][1]:0); if(!need)continue; pc+=(sd?cnt[i][0]:0)+(sL?cnt[i][1]:0); u32 g=trip(l,c,f,o,A.s,A.f,ob,need,in); if((g&need)!=need){ if(pf++<10)printf("PARK fail p%d q%d c%08x f%d A%08x fa%d need%x got%x\n",l.p,l.q,F.C.v[c],f,F.Sv[A.s],A.f,need,g);} } } }
    printf("PARK cases %llu failing groups %llu (%.0fs)\n",(unsigned long long)pc,(unsigned long long)pf,(double)(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout); }
  // FETCH and BACK, by number of men in the window
  if(Mall){ u64 pc[7]={0},pf[7]={0},pfin[7]={0}; vector<CL> o; for(auto&l:F.P){ auto&ob=OB(l.q,l.sq,1); vector<u32> nd(SFv.size(),0); vector<int> cnt(SFv.size(),0); for(size_t i=0;i<SFv.size();i++)if(SFv[i].f&&F.okS[l.q*2+l.sq][SFv[i].s])for(auto&a:arr(l.q,l.sq,SFv[i].s,SFv[i].f))for(int T=1;T<8;T++){int m=0;for(int j=0;j<3;j++)if((T>>j&1)&&a.fl[j])m++; if(m){nd[i]|=1u<<((T-1)*3+m-1);cnt[i]++;}}
      for(int c=0;c<nc;c++)for(int f=0;f<4;f++){ if(!all0[((size_t)l.p*nc+c)*4+f])continue; int z=sz(F.C.v[c]); bool cd=false; for(size_t i=0;i<SFv.size();i++){auto A=SFv[i]; if(!nd[i]||(A.f&f)||!H[c*165+A.s])continue; if(!cd){cand(l.p,l.sp,c,f,o);cd=true;} if(z>5)continue; pc[z]+=cnt[i]; if(inau(l))ca5+=cnt[i]; u32 g=trip(l,c,f,o,A.s,A.f,ob,nd[i],in); if((g&nd[i])!=nd[i]){pf[z]++; if(inau(l))fa5++; {char b[200];sprintf(b,"c%08x f%d A%08x fa%d p-mask %d/%d side %d q-mask %d/%d side %d",F.C.v[c],f,F.Sv[A.s],A.f,F.T.t[l.p].mw,F.T.t[l.p].mb,l.sp,F.T.t[l.q].mw,F.T.t[l.q].mb,l.sq);kinds[b]++;} if(IN(l.p,c,f))pfin[z]++; if(z<6&&pf[z]<10)printf("FETCH fail p%d q%d c%08x f%d A%08x fa%d need%x got%x\n",l.p,l.q,F.C.v[c],f,F.Sv[A.s],A.f,nd[i],g);} } } }
    for(int z=2;z<7;z++)printf("FETCH size %d cases %llu failing groups %llu (start in family %llu)\n",z,(unsigned long long)pc[z],(unsigned long long)pf[z],(unsigned long long)pfin[z]); printf("(%.0fs)\n",(double)(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout); }
  printf("FETCH at most 5 men in the pairs of the author: cases %llu failures %llu; failing kinds in all pairs %zu\n",(unsigned long long)ca5,(unsigned long long)fa5,kinds.size()); for(auto&k:kinds)printf("K %s %llu\n",k.first.c_str(),(unsigned long long)k.second); }
