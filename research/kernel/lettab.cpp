// exact table A(n,o,g,h;Ew,Eb,j) = max over colour splits of the letter bound; binary u128 dump, for given initial rook allowances
#include "letters.hpp"
int main(int argc,char**argv){Letters L(atoi(argv[1]),atoi(argv[2]));vector<Letters::Tab>t;u128 bc[32][9];for(int a=0;a<32;a++){u128 s=0;for(int e=0;e<9;e++)bc[a][e]=s+=L.beta[a][e];} FILE*f=fopen(argv[3],"wb");
 for(int o=0;o<=4;o++)for(int g=0;g<=4;g++)for(int h=0;h<=8;h++)for(int n=0;n<=30;n++){vector<u128>best(729,0);if(n>=o+g+h){L.enemy(n-o-g-h,o,g,h,t);for(auto&x:t){u128 G[9][9];for(int e=0;e<9;e++)for(int q=0;q<9;q++){G[e][q]=0;for(int k=0;k<=min(15,n);k++)G[e][q]+=x[k][e]*bc[n-k][q];}
   for(int a=0;a<9;a++)for(int b=0;b<9;b++){if(n>14+a+b)continue;for(int j=0;j<9;j++){u128 s=0;for(int e=0;e<=a;e++){int lim=min(b,a+b-j-e);if(lim<0)break;s+=G[e][lim];}auto&z=best[(a*9+b)*9+j];if(s>z)z=s;}}}} fwrite(best.data(),16,729,f);}
 fclose(f);}
