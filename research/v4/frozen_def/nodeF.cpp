// node graph with pawns.  node = kings a (white), b (black) both on the edge, pawns; all neighbours filled by neutral unknown men, everything else unknown.
// usage: node8 k part parts  -> files nodesF/P<k>_<index>.txt : for every node of a pawn set: a b windowmask(2 x hex) and edges "e a' b' w' p' use(9+9 q, n8, n3)"
#include "eng14.hpp"
#include <sys/stat.h>
static bool edg(int s){int x=s%8,y=s/8;return x==0||x==7||y==0||y==7;}
static vector<array<u64,2>> psets(int k){vector<array<u64,2>> v;function<void(int,int,u64,u64)> go=[&](int fp,int left,u64 w,u64 b){if(!left){v.push_back({w,b});return;}if(fp==4)return;go(fp+1,left,w,b);for(int x=0;x<2;x++)for(int r=1;r<7;r++){u64 z=bb(r*8+fp*2+x);go(fp+1,left-1,w|z,b);go(fp+1,left-1,w,b|z);}};go(0,k,0,0);return v;}
static u64 mir(u64 m){u64 r=0;FOR(z,m)r|=bb(z^7);return r;}static u64 flp(u64 m){u64 r=0;FOR(z,m)r|=bb(z^56);return r;}
static bool isrep(array<u64,2> p){array<u64,2> a={mir(p[0]),mir(p[1])},b={flp(p[1]),flp(p[0])},c={mir(b[0]),mir(b[1])};return p<=a&&p<=b&&p<=c;}
static void wmask(const St&S,u64&lo,u64&hi){lo=hi=0;for(int i=0;i<nWM;i++)if(!(WM[i]&~S.R)&&admis(S,i))(i<64?lo:hi)|=1ull<<(i&63);}
int main(int ac,char**av){ini();int k=atoi(av[1]),part=atoi(av[2]),parts=atoi(av[3]);mkdir("../cnt/nodesF",0755);auto V=psets(k);int idx=0;for(auto&p:V){if(!isrep(p))continue;int me=idx++;if(me%parts!=part)continue;string fn="../cnt/nodesF/P"+to_string(k)+"_"+to_string(me)+".txt";if(ifstream(fn).good())continue;FILE*f=fopen((fn+".tmp").c_str(),"w");fprintf(f,"P %lx %lx\n",p[0],p[1]);long nn=0,ne=0;auto t0=clock();
  for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(edg(a)&&edg(b)&&dist(a,b)>=2){St S;if(!closed(S,a,b,p[0],p[1]))continue;NORMZ[0]=NORMZ[1]=0;bkstart(S);useclr();const St S00=S;purge(S);usefin();useout(S.bk);Use PU=USE;/* demand of the preparation (doors) */const Use PU1=PU;Use PU0;PU0.clr();const bool two=PU.top()>0||PU.n8[0]+PU.n8[1]+PU.n3[0]+PU.n3[1]>0;useclr();const St S11=S;struct Var{u64 z[2];Use un;};vector<Var> var;{Var v;v.z[0]=v.z[1]=0;v.un.clr();var.push_back(v);}nn++;u64 lo,hi;wmask(S,lo,hi);fprintf(f,"n %d %d %lx %lx\n",a,b,lo,hi);auto out=[&](const St&T,const Use&u){ne++;fprintf(f,"e %d %d %lx %lx ",T.K[0],T.K[1],T.P[0],T.P[1]);uput(f,u);fprintf(f,"\n");};
    auto le=ule;
    // several ways to do one step; only the demands that are not worse than another one in every entry are written
    auto many=[&](auto step){vector<pair<St,Use>> r;for(int st=0;st<(two?2:1);st++)for(auto&v:var)for(int o=0;o<3;o++){const St&S=st?S00:S11;PU=st?PU0:PU1;NORMZ[0]=v.z[0];NORMZ[1]=v.z[1];St S1=S;ORDER=o;St T;useclr();if(!step(S1,T)){break;}usefin();useout(T.bk);USE=comb(PU,USE);bool dom=false;for(auto&x:r)if(le(x.second,USE))dom=true;if(dom)continue;for(size_t i=0;i<r.size();)if(le(USE,r[i].second))r.erase(r.begin()+i);else i++;r.push_back({T,USE});}ORDER=0;for(auto&x:r)out(x.first,x.second);};
    for(int i=0;i<2;i++)FOR(t,KA[S.K[i]])if(edg(t)&&dist(t,S.K[1-i])>=2)many([&](const St&S1,St&T){return kingstep(S1,i,t,T,40,2500);});
    for(int c=0;c<2;c++)FOR(x,S.P[c]){int y=x+(c?8:-8);if(y<8||y>55)continue;many([&](const St&S1,St&T){return pawnback(S1,c,x,T,2500);});}}
  fclose(f);rename((fn+".tmp").c_str(),fn.c_str());printf("%d nodes %ld edges %ld %.1f s\n",me,nn,ne,(clock()-t0)/1e6);fflush(stdout);}printf("sets %d\n",idx);}
