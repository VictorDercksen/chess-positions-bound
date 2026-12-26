// text-free binary dump: for side type 0 (D officers near km: Fd Fl Od Ol G H) and type 1 (M officers near kd: Od=0), kinds k.
// record: int32 type,k,m,fd,fl,od,ol,g,h ; double cum[9]
#include "side.h"
int main(){for(int ty=0;ty<2;ty++)for(int k=0;k<(ty?4:1);k++){Side::V v0=Side::start();if(k==1)v0=Side::add(v0,8);if(k==2)v0=Side::add(v0,9);if(k==3)v0=Side::add(v0,11);int u=k?1:0;
 int om=4-(k==1),gm=4-(k==2),hm=8-(k==3);Side::V vg=v0;
 for(int g=0;g<=gm;g++){if(g)vg=Side::add(vg,4);Side::V vh=vg;for(int h=0;h<=hm&&u+g+h<=15;h++){if(h)vh=Side::add(vh,7);Side::V vo=vh;
  for(int od=0;od<=(ty?0:om)&&u+g+h+od<=15;od++){if(od)vo=Side::add(vo,2);Side::V vp=vo;for(int ol=0;od+ol<=om&&u+g+h+od+ol<=15;ol++){if(ol)vp=Side::add(vp,3);Side::V vd=vp;
   for(int fd=0;u+g+h+od+ol+fd<=15;fd++){if(fd)vd=Side::add(vd,0);Side::V vl=vd;for(int fl=0;u+g+h+od+ol+fd+fl<=15;fl++){if(fl)vl=Side::add(vl,1);
    int r[9]={ty,k,u+g+h+od+ol+fd+fl,fd,fl,od,ol,g,h};Cum c=Side::cum(vl);fwrite(r,4,9,stdout);fwrite(&c[0],8,9,stdout);}}}}}}}}
