// own checks of W1, W2, W5 from the share tables. args: bound B on D (L) bishops among the others, total bound per colour in w u w' (99 = none)
#include "win.hpp"
vector<Con> L;map<Con,int> id;vector<unsigned> S[2];
int B,TB;
static inline unsigned* sh(int g,int c){return &S[g][(size_t)c*1458];}
void load(int g){string f=string("share")+char('0'+g)+".bin";FILE*h=fopen(f.c_str(),"rb");S[g].resize(L.size()*1458);size_t n=fread(&S[g][0],4,S[g].size(),h);if(n!=S[g].size()){puts("short");exit(1);}fclose(h);}
struct Code{int code;Con c;int n[3];};vector<Code> K; // strip codes (DLD)
Con add(Con a,const Con&b){for(int i=0;i<8;i++)a[i]+=b[i];return a;}
bool sub(const Con&a,const Con&b,Con&r){for(int i=0;i<8;i++){if(a[i]<b[i])return false;r[i]=a[i]-b[i];}return true;}
int main(int ac,char**av){B=atoi(av[1]);TB=atoi(av[2]);L=allCon();for(size_t i=0;i<L.size();i++)id[L[i]]=i;load(0);load(1);
 for(int a=0;a<9;a++)for(int b=0;b<9;b++)for(int c=0;c<9;c++){int v[3]={a,b,c};bool ok=true;Code k;k.c=Con{};for(int i=0;i<3;i++){k.n[i]=v[i];if(v[i]){if(!fits(v[i]-1,i))ok=false;k.c[v[i]-1]++;}}k.code=a*81+b*9+c;if(ok)K.push_back(k);}
 printf("strip codes %zu\n",K.size());
 // game: 0 alternating with pair (w,b); 1: tempo white, base y only
 auto run=[&](int game,int w,int b){Con base{};if(!game)base[w]++;base[b]++;int nb=game?1:2;bool nn=!game&&w==3&&b==7;
  vector<char> F(L.size(),0);int all=0;vector<int> mem;
  for(size_t i=0;i<L.size();i++){Con o;if(!sub(L[i],base,o))continue;if(tot(o)>6-nb||o[1]+o[5]>B||o[2]+o[6]>B)continue;if(nn&&tot(o)==o[3]+o[7])continue;
    unsigned*s=sh(game,i);unsigned long N=0,g=0;for(int k=0;k<729;k++){N+=s[2*k];g+=s[2*k+1];}all++;if(2*g>N&&g){F[i]=1;mem.push_back(i);}else {printf("  no main: ");for(int x:L[i])printf("%d",x);puts("");}}
  int start=mem.size();long cases=0,fails=0;double worst=9;
  // best L code for (c, L multiset); store per c list of (rest content o', strip code, share)
  auto test=[&](int i,const Code&t,double&best)->bool{const Con&c=L[i];Con o;sub(c,base,o);unsigned*s=sh(game,i);best=0;
    for(auto&k:K){Con r;if(!sub(o,k.c,r))continue;Con c2=add(add(base,r),t.c);if(tot(c2)>6)continue;auto it=id.find(c2);if(it==id.end()||!F[it->second])continue;
      if(!s[2*k.code])continue;unsigned*s2=sh(game,it->second);if(!s2[2*t.code])continue;
      double v=(double)s[2*k.code+1]/s[2*k.code]+(double)s2[2*t.code+1]/s2[2*t.code];if(v>best)best=v;if(best>1.3)break;}
    return best>1+1e-9;};
  for(bool ch=true;ch;){ch=false;for(int i:mem)if(F[i]){for(auto&t:K){const Con&c=L[i];if(c[1]+c[5]+t.c[1]+t.c[5]>TB||c[2]+c[6]+t.c[2]+t.c[6]>TB)continue;double b;if(!test(i,t,b)){F[i]=0;ch=true;break;}}}}
  int fin=0;for(int i:mem)fin+=F[i];
  long lastc=0;for(int i:mem)if(F[i])for(auto&t:K){const Con&c=L[i];if(c[1]+c[5]+t.c[1]+t.c[5]>TB||c[2]+c[6]+t.c[2]+t.c[6]>TB)continue;double b;lastc++;test(i,t,b);worst=min(worst,b);}
  printf("W1 game %d pair %d %d: contents %d, with main %d, closed family %d, cases %ld, least best sum %.4f\n",game,w,b,all,start,fin,lastc,worst);
  if(fin<all&&fin>all-40){for(int i:mem)if(!F[i]){printf("   dropped ");for(int x:L[i])printf("%d",x);puts("");}}
  fflush(stdout);
  if(!game){ // W2
   long n=0,f=0;for(int i:mem)if(F[i]){const Con&c=L[i];Con o;sub(c,base,o);unsigned*s=sh(0,i);
    for(auto&t:K){if(c[1]+c[5]+t.c[1]+t.c[5]>TB||c[2]+c[6]+t.c[2]+t.c[6]>TB)continue;for(int T=1;T<8;T++){Con tp{};int nt=0,sz=__builtin_popcount(T),dc=0,lc=0;for(int j=0;j<3;j++)if(T>>j&1){if(j==1)lc++;else dc++;if(t.n[j]){tp[t.n[j]-1]++;nt++;}}
      if(nt==sz)continue;bool can=false;for(int e=0;e<8;e++)if(o[e]){int D=tp[1]+tp[5]+((e&3)==1),Lb=tp[2]+tp[6]+((e&3)==2);if(D<=dc&&Lb<=lc)can=true;}
      if(!can)continue;n++;bool ok=false;
      for(auto&k:K){Con r;if(!sub(o,k.c,r))continue;Con c1=add(add(base,r),t.c);if(tot(c1)>6)continue;auto it=id.find(c1);if(it==id.end()||!F[it->second])continue;if(!s[2*k.code])continue;unsigned*s1=sh(0,it->second);if(!s1[2*t.code])continue;
        if((double)s[2*k.code+1]/s[2*k.code]+(double)s1[2*t.code+1]/s1[2*t.code]<=1+1e-9)continue;
        Con o1=add(r,t.c);
        for(auto&u:K){int nu=0;for(int j=0;j<3;j++)if((T>>j&1)&&u.n[j])nu++;if(nu!=nt+1)continue;Con r2;if(!sub(o1,u.c,r2))continue;Con c2=add(add(base,r2),k.c);if(tot(c2)>6)continue;auto i2=id.find(c2);if(i2==id.end()||!F[i2->second])continue;unsigned*s2=sh(0,i2->second);
          if(!s1[2*u.code]||!s2[2*k.code])continue;if((double)s1[2*u.code+1]/s1[2*u.code]+(double)s2[2*k.code+1]/s2[2*k.code]>1+1e-9){ok=true;break;}}
        if(ok)break;}
      if(!ok){f++;if(f<=5){printf("   W2 fail c ");for(int x:c)printf("%d",x);printf(" t %d T %d\n",t.code,T);}}
     }}}
   printf("W2 pair %d %d cases %ld fails %ld\n",w,b,n,f);
   // W2 second part: keep a man that fits dark / light
   long n2=0,f2=0;for(int i:mem)if(F[i]){const Con&c=L[i];Con o;sub(c,base,o);unsigned*s=sh(0,i);for(int col=1;col<=2;col++){int bad=col==1?2:1;auto has=[&](const Con&x){for(int e=0;e<8;e++)if(x[e]&&(e&3)!=bad)return true;return false;};if(!has(o))continue;
     for(auto&t:K){if(c[1]+c[5]+t.c[1]+t.c[5]>TB||c[2]+c[6]+t.c[2]+t.c[6]>TB)continue;n2++;bool ok=false;for(auto&k:K){Con r;if(!sub(o,k.c,r))continue;Con o1=add(r,t.c);if(!has(o1))continue;Con c1=add(base,o1);if(tot(c1)>6)continue;auto it=id.find(c1);if(it==id.end()||!F[it->second])continue;unsigned*s1=sh(0,it->second);if(!s[2*k.code]||!s1[2*t.code])continue;
        if((double)s[2*k.code+1]/s[2*k.code]+(double)s1[2*t.code+1]/s1[2*t.code]>1+1e-9){ok=true;break;}}
        if(!ok)f2++;}}}
   printf("W2 keep pair %d %d cases %ld fails %ld\n",w,b,n2,f2);fflush(stdout);}
  return F;};
 vector<vector<char>> FC(64),FT(8);
 for(int w=0;w<4;w++)for(int b=4;b<8;b++){int kw=w&3,kb=b&3;if((kw==1&&kb==1)||(kw==2&&kb==2))continue;FC[w*8+b]=run(0,w,b);}
 for(int b=4;b<8;b++)FT[b]=run(1,0,b);
 // W5: window w content c in C'(y) (tempo), t holds a white man p with (p,y) base pair -> placement good for tempo game in w and for alternating game in w'
 for(int y=4;y<8;y++){Con base{};base[y]++;long n=0,f=0,ff=0;map<string,int> ex;
  for(size_t i=0;i<L.size();i++)if(FT[y][i]){const Con&c=L[i];Con o;sub(c,base,o);unsigned*s=sh(1,i);
   for(auto&t:K){if(c[1]+c[5]+t.c[1]+t.c[5]>TB||c[2]+c[6]+t.c[2]+t.c[6]>TB)continue;bool val=false;for(int p=0;p<4;p++)if(t.c[p]){int k=y&3;if(!((k==1&&p==1)||(k==2&&p==2)||(k==3&&p==3)))val=true;}
     if(!val)continue;n++;bool ok=false;
     for(auto&k:K){Con r;if(!sub(o,k.c,r))continue;Con c1=add(add(base,r),t.c);if(tot(c1)>6)continue;auto it=id.find(c1);if(it==id.end())continue;int j=it->second;bool in=false;for(int p=0;p<4;p++)if(t.c[p]&&!FC[p*8+y].empty()&&FC[p*8+y][j]&&!(p==3&&y==7))in=true;if(!in)continue;
       unsigned*s1=sh(0,j);if(!s[2*k.code]||!s1[2*t.code])continue;if((double)s[2*k.code+1]/s[2*k.code]+(double)s1[2*t.code+1]/s1[2*t.code]>1+1e-9){ok=true;break;}}
     if(!ok)f++;}}
  printf("W5 y %d cases %ld fails %ld\n",y,n,f);fflush(stdout);}
}
