// B+ with D empty: window w holds the pair and at most 1 other man (or two bishops of one colour d, no d-bishop ahead); strip S = w'\w holds any men (at least 1).
// claim: w -> w' -> w brings a state with fewer men on S and a content in C(pair). tables of check_v2.
#include "win.hpp"
vector<Con> L;map<Con,int> id;vector<unsigned> S;struct Code{int code;Con c;int men;};vector<Code> K;
Con add(Con a,const Con&b){for(int i=0;i<8;i++)a[i]+=b[i];return a;}
bool sub(const Con&a,const Con&b,Con&r){for(int i=0;i<8;i++){if(a[i]<b[i])return false;r[i]=a[i]-b[i];}return true;}
int main(){L=allCon();for(size_t i=0;i<L.size();i++)id[L[i]]=i;S.resize(L.size()*1458);FILE*h=fopen("../check_v2/share0.bin","rb");if(fread(&S[0],4,S.size(),h)!=S.size())return 1;
 for(int a=0;a<9;a++)for(int b=0;b<9;b++)for(int c=0;c<9;c++){int v[3]={a,b,c};bool ok=true;Code k;k.c=Con{};k.men=0;for(int i=0;i<3;i++)if(v[i]){k.men++;if(!fits(v[i]-1,i))ok=false;k.c[v[i]-1]++;}k.code=a*81+b*9+c;if(ok)K.push_back(k);}
 auto sh=[&](int i,int code,double&v){unsigned*s=&S[(size_t)i*1458];if(!s[2*code])return false;v=(double)s[2*code+1]/s[2*code];return true;};
 long n=0,f=0;int minred=9;
 for(int w=0;w<4;w++)for(int b=4;b<8;b++){int kw=w&3,kb=b&3;if(kw==kb&&kw)continue;Con base{};base[w]++;base[b]++;auto inF=[&](const Con&c){Con o;if(!sub(c,base,o))return false;return tot(o)<=4&&o[1]+o[5]<=2&&o[2]+o[6]<=2;};long n0=0,f0=0;
  for(size_t i=0;i<L.size();i++){Con o;if(!sub(L[i],base,o)||tot(o)>2)continue;int two=0;if(tot(o)==2){if(o[1]+o[5]==2)two=1;else if(o[2]+o[6]==2)two=2;else continue;}
   for(auto&t:K){if(!t.men)continue;Con a=add(L[i],t.c);if(a[1]+a[5]>4||a[2]+a[6]>4||a[1]>3||a[2]>3||a[5]>3||a[6]>3)continue;if(two&&t.c[two]+t.c[two+4])continue;n0++;bool ok=false;int red=0;
    for(auto&k:K){Con r;if(!sub(o,k.c,r))continue;Con c1=add(add(base,r),t.c);if(tot(c1)>6||!inF(c1))continue;int j=id[c1];double x,y;if(!sh(i,k.code,x)||!sh(j,t.code,y)||x+y<=1+1e-9)continue;Con o1=add(r,t.c);
     for(auto&u:K){if(u.men>=t.men)continue;Con r2;if(!sub(o1,u.c,r2))continue;Con c2=add(add(base,r2),k.c);if(tot(c2)>6||!inF(c2))continue;int l=id[c2];if(!sh(j,u.code,x)||!sh(l,k.code,y)||x+y<=1+1e-9)continue;ok=true;red=max(red,t.men-u.men);}}
    if(!ok){f0++;if(f0<4){printf("  fail c ");for(int x:L[i])printf("%d",x);printf(" t ");for(int x:t.c)printf("%d",x);puts("");}}}}
  printf("pair %d %d cases %ld fails %ld\n",w,b,n0,f0);n+=n0;f+=f0;}
 printf("ALL %ld fails %ld\n",n,f);}
