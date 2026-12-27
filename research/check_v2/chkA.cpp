// statement (A): man x (white, type tau) in the window, content c in U = union of C(pair). Neighbour strip t arbitrary subject to totals in w u w'.
// step ok if L exists with x kept, c'' in C(x,z) for a valid z (NN with a third non-knight). mode 0: totals per colour <=4; mode 1: in addition <=3 of one side
#include "win.hpp"
vector<Con> L;map<Con,int> id;vector<unsigned> S;struct Code{int code;Con c;};vector<Code> K;
Con add(Con a,const Con&b){for(int i=0;i<8;i++)a[i]+=b[i];return a;}
bool inC(const Con&c,int w,int b){int kw=w&3,kb=b&3;if(kw==kb&&(kw==1||kw==2))return false;Con o=c;if(!o[w])return false;o[w]--;if(!o[b])return false;o[b]--;if(tot(o)>4||o[1]+o[5]>2||o[2]+o[6]>2)return false;if(kw==3&&kb==3&&tot(o)==o[3]+o[7])return false;return true;}
bool inUt(const Con&c,int x){for(int z=4;z<8;z++)if(inC(c,x,z))return true;return false;}
bool inU(const Con&c){for(int w=0;w<4;w++)if(inUt(c,w))return true;return false;}
int main(int ac,char**av){int mode=atoi(av[1]);L=allCon();for(size_t i=0;i<L.size();i++)id[L[i]]=i;S.resize(L.size()*1458);FILE*h=fopen("share0.bin","rb");if(fread(&S[0],4,S.size(),h)!=S.size())return 1;
 for(int a=0;a<9;a++)for(int b=0;b<9;b++)for(int c=0;c<9;c++){int v[3]={a,b,c};bool ok=true;Code k;k.c=Con{};for(int i=0;i<3;i++)if(v[i]){if(!fits(v[i]-1,i))ok=false;k.c[v[i]-1]++;}k.code=a*81+b*9+c;if(ok)K.push_back(k);}
 auto okT=[&](const Con&c){if(c[1]+c[5]>4||c[2]+c[6]>4)return false;if(mode)for(int i:{1,2,5,6})if(c[i]>3)return false;return true;};
 for(int x=0;x<4;x++){long n=0,f=0,n2=0,f2=0,inval=0;map<string,long> ex;for(size_t i=0;i<L.size();i++){const Con&c=L[i];if(!c[x]||!inU(c))continue;bool v=false;for(int z=4;z<8;z++)if(c[z]&&!(((z&3)==x)&&(x==1||x==2)))v=true;if(!v){inval++;continue;}
   bool already=inUt(c,x);unsigned*s=&S[i*1458];for(auto&t:K){if(!okT(add(c,t.c)))continue;(already?n:n2)++;bool ok=false;
    for(auto&k:K){Con r=c;bool su=true;for(int q=0;q<8;q++){if(r[q]<k.c[q]){su=false;break;}r[q]-=k.c[q];}if(!su||!r[x])continue;Con c2=add(r,t.c);if(tot(c2)>6||!inUt(c2,x))continue;
      // x itself is kept (r[x]>=1); the partner z may be on the strip
      auto it=id.find(c2);if(it==id.end())continue;unsigned*s2=&S[it->second*(size_t)1458];if(!s[2*k.code]||!s2[2*t.code])continue;if((double)s[2*k.code+1]/s[2*k.code]+(double)s2[2*t.code+1]/s2[2*t.code]>1+1e-9){ok=true;break;}}
    if(!ok){(already?f:f2)++;string e;for(int q:c)e+=char('0'+q);ex[e+(already?" in":" out")]++;}}}
  printf("tau %d: c already in C(x,.): cases %ld fails %ld ; c in U only: cases %ld fails %ld ; contents with only invalid partners %ld\n",x,n,f,n2,f2,inval);int q=0;for(auto&e:ex)if(q++<12)printf("   %s %ld\n",e.first.c_str(),e.second);}
}
