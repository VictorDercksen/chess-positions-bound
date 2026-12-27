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
int main(int c,char**v){for(int s=0;s<12;s++){int x=s%4,y=s/4;((x+y)&1?AL[2]:AL[1])|=1u<<s;for(int d=0;d<8;d++){int X=x+D[d][0],Y=y+D[d][1];while(X>=0&&Y>=0&&X<4&&Y<3){ry[s][d].push_back(Y*4+X);X+=D[d][0];Y+=D[d][1];}}for(auto&k:KN){int X=x+k[0],Y=y+k[1];if(X>=0&&Y>=0&&X<4&&Y<3)kn[s].push_back(Y*4+X);}}
 f1.resize(pw[6]);f2.resize(pw[6]);good.resize(pw[6]); // input: lines "W par z:cell ..." (z 0..3 white Q R B N, 4..7 black) followed by a line MEMBER or not
 string l;int n=0,ok=0;bool any=false;while(getline(cin,l)){if(l[0]=='W'){istringstream is(l);string t;int par;is>>t>>par;vector<pair<int,int>> p;T8 k{};while(is>>t){int z,ce;sscanf(t.c_str(),"%d:%d",&z,&ce);int x=ce%4,y=ce/4;if(par)x=3-x;ce=y*4+x;int kd=z&3,ty_=(z>>2)*4+(kd<2?0:kd==3?3:((x+y)&1?2:1));p.push_back({ty_,ce});k[ty_]++;}if(g_(k,p))any=true;}
   else if(l.substr(0,6)=="MEMBER"){n++;ok+=any;if(!any)cout<<"not good: "<<l.substr(0,110)<<"\n";any=false;}}
 printf("members %d, with a good placement in one of the two windows %d\n",n,ok);}
