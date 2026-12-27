// entering / leaving a window: content c (base pair + others), man x enters on cell l.  need placement X of c with l empty, the base man u of the other colour has a move to v != l,
// X, X' good for c;  X+x, X'+x good for c+x; and c+x in Fam_beta(caps).   good sets recomputed with the search of wl.cpp
#define main main_
#include "wl2.cpp"
#undef main
typedef array<int,8> T8;static map<T8,vector<unsigned char>> GD;
static int idx(const T8&t){return 0;}
static const vector<unsigned char>& goodset(const T8&t){auto it=GD.find(t);if(it!=GD.end())return it->second;m=0;for(int i=0;i<8;i++)for(int e=0;e<t[i];e++)ty[m++]=i;vector<unsigned char> r(pw[m],0);TB.clear();Res q=run();if(q.G)for(int i=0;i<pw[m];i++)r[i]=good[i];return GD[t]=r;}
static int enc(const vector<pair<int,int>>&v){// (type,cell) sorted by type
  auto w=v;sort(w.begin(),w.end());int id=0;for(size_t i=0;i<w.size();i++)id+=w[i].second*pw[i];return id;}
static bool g_(const T8&t,const vector<pair<int,int>>&v){return goodset(t)[enc(v)];}
int main(int c,char**v){int mc=atoi(v[1]),xt=atoi(v[2]);for(int s=0;s<12;s++){int x=s%4,y=s/4;((x+y)&1?AL[2]:AL[1])|=1u<<s;for(int d=0;d<8;d++){int X=x+D[d][0],Y=y+D[d][1];while(X>=0&&Y>=0&&X<4&&Y<3){ry[s][d].push_back(Y*4+X);X+=D[d][0];Y+=D[d][1];}}for(auto&k:KN){int X=x+k[0],Y=y+k[1];if(X>=0&&Y>=0&&X<4&&Y<3)kn[s].push_back(Y*4+X);}}
 f1.resize(pw[6]);f2.resize(pw[6]);good.resize(pw[6]);
 // leaving: content c with base pair (white O, black u), white O stands on e and leaves; afterwards white has outside tempo.  need X good (alternating) with a white O on e and X without him good for the outside-tempo table
 long tests=0,fail=0;string ex;map<T8,vector<unsigned char>> GX;auto gx=[&](const T8&t)->const vector<unsigned char>&{auto it=GX.find(t);if(it!=GX.end())return it->second;m=0;for(int i=0;i<8;i++)for(int e=0;e<t[i];e++)ty[m++]=i;vector<unsigned char> r(pw[m],0);TB.clear();EXT=true;Res q=run();EXT=false;if(q.G)for(int i=0;i<pw[m];i++)r[i]=good[i];return GX[t]=r;};
 function<void(T8&,int,int)> go=[&](T8&t,int k,int left){if(k==8){int b=t[4]+t[5]+t[6]+t[7];if(!t[xt]||!b)return;bool lim=false;for(int u=4;u<8;u++)if(t[u]){T8 o=t;o[xt]--;o[u]--;if(o[1]+o[5]<=2&&o[2]+o[6]<=2)lim=true;}if(!lim)return;T8 r=t;r[xt]--;const auto&g1=goodset(t);const auto&g2=gx(r);int mm=0,tt[6];for(int i=0;i<8;i++)for(int e=0;e<t[i];e++)tt[mm++]=i;
     // man 0 is a white O; removing him divides the index by 12
     int ix=0;while(tt[ix]!=xt)ix++;int P=pw[ix];unsigned got=0;for(int id=0;id<pw[mm];id++)if(g1[id]&&g2[id%P+id/(P*12)*P])got|=1u<<(id/P%12);tests+=__builtin_popcount(AL[xt]);if((got&AL[xt])!=AL[xt]){fail+=__builtin_popcount(AL[xt]&~got);if(ex.size()<300){for(int e:t)ex+=char('0'+e);ex+=" ";}}return;}
   for(int e=0;e<=left;e++){t[k]=e;go(t,k+1,left-e);}t[k]=0;};T8 z{};go(z,0,mc);printf("leaving, contents up to %d men: tests %ld fail %ld %s\n",mc,tests,fail,ex.c_str());}
