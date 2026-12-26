#include "frc.hpp"
// greatest closed family for empty windows
bool okT(const TS&h,int a,int b,int c,int dA,int lA,int dI,int lI,int dN,int lN,bool carry,string*why=0){
    for(int a2=0;a2<=dN&&a+a2<=3;a2++)for(int b2=0;b2<=lN&&b+b2<=3;b2++)for(int c2=0;a2+b2+c2<=dN+lN;c2++)
      for(int x=0;x<(carry?3:1);x++){if(carry&&((x==0&&!a)||(x==1&&!b)||(x==2&&!c)))continue;bool ok=false;
        for(int la=(carry&&x==0);la<=a&&!ok;la++)for(int lb=(carry&&x==1);lb<=b&&!ok;lb++)for(int lc=(carry&&x==2);lc<=c&&!ok;lc++){
          if(la+a2>3||lb+b2>3||lc+c2>7)continue; if(!h.has(la+a2,lb+b2,lc+c2))continue;
          if(la>dI||lb>lI||la+lb+lc>dI+lI)continue; int ea=a-la,eb=b-lb,ec=c-lc; if(ea>dA||eb>lA||ea+eb+ec>dA+lA)continue; ok=true;}
        if(!ok){if(why)*why="N'="+to_string(a2)+to_string(b2)+to_string(c2)+" x"+to_string(x);return false;}}
  return true;}
int main(){loadCT("comp5.txt","comp6.txt");
 for(int mode=0;mode<3;mode++)for(int carry=0;carry<2;carry++){TS g=CT[0];g.add(0,3,3);g.add(3,0,3);g.add(2,2,2);bool ch=true;while(ch){ch=false;for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<8;c++)if(g.has(a,b,c)&&a+b+c){string y;bool ok=true;
   if(mode!=1)ok=ok&&okT(g,a,b,c,2,1,4,5,1,2,carry,&y)&&okT(g,a,b,c,1,2,5,4,2,1,carry,&y);
   if(mode!=0)ok=ok&&okT(g,a,b,c,2,2,4,4,2,2,carry,&y);
   if(!ok){int i=(a*4+b)*8+c;g.w[i>>6]&=~(1ull<<(i&63));ch=true;if(a+b+c<=3)printf("rm %d%d%d %s\n",a,b,c,y.c_str());}}}
  printf("mode %d carry %d:",mode,carry);for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<8;c++)if(g.has(a,b,c))printf(" %d%d%d",a,b,c);puts("");}
}
