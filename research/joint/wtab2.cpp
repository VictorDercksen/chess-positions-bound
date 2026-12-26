// cumulative officer counts by class vector. record int32 k,m,fd,fl,od,ol,g,h,0 ; double cum[9]. "dark" = colour of the relevant king.
#include "side.h"
typedef Side::V V;V sumv(V a,const V&b){for(int i=0;i<648;i++)a[i]+=b[i];return a;}
int main(int c,char**v){int nr=c>1?atoi(v[1]):0;V e=Side::start();for(int i=0;i<nr;i++)e=Side::add(e,14);auto A=[](V v,int c){return Side::add(v,c);};
 struct K{V v;int u,om,gm,hm;};vector<K> ks={{e,0,4,4,8},{A(e,8),1,3,4,8},{A(e,9),1,4,3,8},{A(e,11),1,4,4,7},{A(A(e,11),8),2,3,4,7},{A(A(e,11),9),2,4,3,7},
  {sumv(A(A(e,8),12),A(A(e,14),15)),2,3,3,8},{A(A(e,8),9),2,3,3,8},{A(A(e,8),8),2,2,4,8},{A(A(e,9),9),2,4,2,8}};
 for(int k=0;k<(int)ks.size();k++){auto&K_=ks[k];int u=K_.u+nr;V vg=K_.v;for(int g=0;g<=K_.gm;g++){if(g)vg=A(vg,4);V vh=vg;for(int h=0;h<=K_.hm&&u+g+h<=15;h++){if(h)vh=A(vh,7);V vo=vh;
  for(int od=0;od<=K_.om&&u+g+h+od<=15;od++){if(od)vo=A(vo,2);V vp=vo;for(int ol=0;od+ol<=K_.om&&u+g+h+od+ol<=15;ol++){if(ol)vp=A(vp,3);V vd=vp;
   for(int fd=0;u+g+h+od+ol+fd<=15;fd++){if(fd)vd=A(vd,0);V vl=vd;for(int fl=0;u+g+h+od+ol+fd+fl<=15;fl++){if(fl)vl=A(vl,1);int r[9]={k,u+g+h+od+ol+fd+fl,fd,fl,od,ol,g,h,0};Cum c=Side::cum(vl);fwrite(r,4,9,stdout);fwrite(&c[0],8,9,stdout);}}}}}}}}
