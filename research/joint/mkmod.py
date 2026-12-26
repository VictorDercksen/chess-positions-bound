# makes jmod.h (exact arithmetic modulo a 48-bit prime, weights must be dyadic rationals) from jdp.h
s=open('jdp.h').read()
s=s.replace('#include <immintrin.h>','''#include <immintrin.h>
static double MP,MPI; static long long MPL;
static long long mulL(long long a,long long b){return (long long)((__int128)a*b%MPL);}
static double toMod(double w){long long k=0;while(w!=floor(w)){w*=2;k++;assert(k<60);}long long r=(long long)w%MPL,h=(MPL+1)/2;while(k--)r=mulL(r,h);if(r>MPL/2)r-=MPL;return (double)r;}
static inline __m512d redv(__m512d x){__m512d q=_mm512_roundscale_pd(_mm512_mul_pd(x,_mm512_set1_pd(MPI)),0);return _mm512_fnmadd_pd(q,_mm512_set1_pd(MP),x);}
static inline __m512d mulv(__m512d x,__m512d w,__m512d wp){__m512d h=_mm512_mul_pd(x,w),l=_mm512_fmsub_pd(x,w,h),q=_mm512_roundscale_pd(_mm512_mul_pd(x,wp),0);return _mm512_add_pd(_mm512_fnmadd_pd(q,_mm512_set1_pd(MP),h),l);}
static inline double red1(double x){double q=nearbyint(x*MPI);return fma(-q,MP,x);}''')
s=s.replace('float','double').replace('(size_t)(nrow[d]+4)*64','(size_t)(nrow[d]+4)*128').replace('mx*1024','mx*2048')
s=s.replace('for(size_t i=0;i<n;i++)q[i]+=a[i];}}','for(size_t i=0;i<n;i++)q[i]=red1(q[i]+a[i]);}}')
s=s.replace('struct Op{int src,dst,ty;double w;};','struct Op{int src,dst,ty;double w,wp;bool one;};')
s=s.replace('ops->push_back({src,it.first->second,ty,(double)w});','{double z=toMod(w);ops->push_back({src,it.first->second,ty,z,z/MP,w==1});}')
i=s.index('  __m512i perm='); j=s.index('  int np=ps.st[f].size();'); s=s[:i]+s[j:]
i=s.index("     for(int m=0;m<=rm;m+=4){"); j=s.index("    for(int d=0;d<P.n;d++)sp[d]=N+")
s=s[:i]+'''     for(int m=0;m<=rm;m++){__m512d x0=_mm512_setzero_pd(),x1=x0,y0=x0,y1=x0;
      auto ac=[&](const Op&o,const double*z,__m512d&u0,__m512d&u1){__m512d a0=_mm512_loadu_pd(z),a1=_mm512_loadu_pd(z+8);if(!o.one){__m512d w=_mm512_set1_pd(o.w),wp=_mm512_set1_pd(o.wp);a0=mulv(a0,w,wp);a1=mulv(a1,w,wp);}u0=_mm512_add_pd(u0,a0);u1=_mm512_add_pd(u1,a1);};
      for(int i=a;i<a1;i++)ac(op[i],sp[op[i].src]+m*16,x0,x1),((i-a)%12==11?(void)(x0=redv(x0),x1=redv(x1)):(void)0);
      if(m)for(int i=a1;i<a2;i++)ac(op[i],sp[op[i].src]+(m-1)*16,x0,x1),((i-a)%12==11?(void)(x0=redv(x0),x1=redv(x1)):(void)0);
      if(a2<b){for(int i=a2;i<b;i++)ac(op[i],sp[op[i].src]+m*16,y0,y1),((i-a2)%12==11?(void)(y0=redv(y0),y1=redv(y1)):(void)0);
       y0=redv(y0);y1=redv(y1);x1=_mm512_add_pd(x1,_mm512_castsi512_pd(_mm512_alignr_epi64(_mm512_castpd_si512(y1),_mm512_castpd_si512(y0),7)));x0=_mm512_add_pd(x0,_mm512_castsi512_pd(_mm512_alignr_epi64(_mm512_castpd_si512(y0),_mm512_setzero_si512(),7)));}
      _mm512_store_pd(q+m*16,redv(x0));_mm512_store_pd(q+m*16+8,redv(x1));}}
'''+s[j:]
i=s.index("__m512 c=_mm512_set1_ps((double)g.second);"); j=s.index("  }}\n // all positions of kd")
s=s[:i]+'''__m512d c=_mm512_set1_pd((double)g.second);bops+=rm+1;
      for(int m=0;m<=rm*2+1;m++)_mm512_store_pd(q+m*8,redv(_mm512_fmadd_pd(c,_mm512_loadu_pd(s+m*8),_mm512_load_pd(q+m*8))));}}
'''+s[j:]
s=s.replace("+d]+=a[(size_t)(off[F][p]+m)*16+d];","+d]=red1(res[s.st][(size_t)(off[8][q]+m)*16+d]+a[(size_t)(off[F][p]+m)*16+d]);")
open('jmod.h','w').write(s)
m=open('jmain.cpp').read().replace('jdp.h','jmod.h').replace('int main(int c,char**v){string mode','int main(int c,char**v){MPL=atoll(getenv("PRIME"));MP=MPL;MPI=1/MP;string mode')
open('jmainmod.cpp','w').write(m)
t=open('jtest.cpp').read().replace('jdp.h','jmod.h').replace('int main(int c,char**v){','int main(int c,char**v){MPL=atoll(getenv("PRIME"));MP=MPL;MPI=1/MP;')
# exact comparison: brute force in double is exact when all weights are small dyadic numbers
t=t.replace('uniform_real_distribution<double>U(.3,1.3);','auto U=[](mt19937&g){return (1+g()%6)/4.;};').replace('worst=max(worst,fabs(x-e.second)/e.second)','{double y=toMod(e.second);if(x!=y&&fabs(x-y)!=MP)worst++;}')
open('jtestmod.cpp','w').write(t)
