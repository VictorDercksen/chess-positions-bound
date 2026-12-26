// dumps W*(k,m,o,g,h,E)= max over colour splits. binary doubles [4][16][5][5][9][9]
#include "side.h"
static double W[4][16][5][5][9][9];
int main(int c,char**v){int omax=4,gmax=4,hmax=8;
 for(int k=0;k<4;k++){Side::V v0=Side::start();if(k==1)v0=Side::add(v0,8);if(k==2)v0=Side::add(v0,9);if(k==3)v0=Side::add(v0,11);int used=k?1:0;Side::V vg=v0;
  for(int g=0;g<=gmax;g++){if(g)vg=Side::add(vg,4);Side::V vh=vg;for(int h=0;h<=hmax&&used+g+h<=15;h++){if(h)vh=Side::add(vh,7);Side::V vo=vh;
   for(int od=0;od<=omax&&used+g+h+od<=15;od++){if(od)vo=Side::add(vo,2);Side::V vp=vo;for(int ol=0;od+ol<=omax&&used+g+h+od+ol<=15;ol++){if(ol)vp=Side::add(vp,3);Side::V vd=vp;
    for(int fd=0;used+g+h+od+ol+fd<=15;fd++){if(fd)vd=Side::add(vd,0);Side::V vl=vd;for(int fl=0;used+g+h+od+ol+fd+fl<=15;fl++){if(fl)vl=Side::add(vl,1);int m=used+g+h+od+ol+fd+fl;Cum cu=Side::cum(vl);
     for(int E=0;E<9;E++){double&x=W[k][m][od+ol][g][h][E];x=max(x,cu[E]);}}}}}}}}
 fwrite(W,sizeof W,1,stdout);}
