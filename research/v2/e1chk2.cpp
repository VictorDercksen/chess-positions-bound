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
int main(int c,char**v){int mc=atoi(v[1]);for(int s=0;s<12;s++){int x=s%4,y=s/4;((x+y)&1?AL[2]:AL[1])|=1u<<s;for(int d=0;d<8;d++){int X=x+D[d][0],Y=y+D[d][1];while(X>=0&&Y>=0&&X<4&&Y<3){ry[s][d].push_back(Y*4+X);X+=D[d][0];Y+=D[d][1];}}for(auto&k:KN){int X=x+k[0],Y=y+k[1];if(X>=0&&Y>=0&&X<4&&Y<3)kn[s].push_back(Y*4+X);}}
 f1.resize(pw[6]);f2.resize(pw[6]);good.resize(pw[6]);long tests=0,fail=0,nop=0;string ex,nx;
 function<void(T8&,int,int)> go=[&](T8&t,int k,int left){if(k==8){int w=t[0]+t[1]+t[2]+t[3],b=t[4]+t[5]+t[6]+t[7];if(!w||!b)return;
   for(int a=0;a<4;a++)for(int bb=4;bb<8;bb++){if(!t[a]||!t[bb]||(a==3&&bb==7)||(a&&a<3&&bb==a+4))continue;{T8 o=t;o[a]--;o[bb]--;if(o[1]+o[5]>2||o[2]+o[6]>2)continue;}for(int x=0;x<8;x++){int u=x<4?bb:a;T8 q=t;q[x]++;if(q[1]+q[5]>3||q[2]+q[6]>3)continue;{bool any=false;for(int a2=0;a2<4;a2++)for(int b2=4;b2<8;b2++)if(q[a2]&&q[b2]&&!(a2==3&&b2==7)&&!(a2&&a2<3&&b2==a2+4)){T8 o=q;o[a2]--;o[b2]--;if(o[1]+o[5]<=2&&o[2]+o[6]<=2)any=true;}if(!any){nop++;if(nx.size()<200){for(int e:t)nx+=char('0'+e);nx+="+"+to_string(x)+" ";}}}for(int l=0;l<12;l++){if(!(AL[x&3]>>l&1))continue;tests++;bool ok=false;
      int mm=0,tt[6];for(int i=0;i<8;i++)for(int e=0;e<t[i];e++)tt[mm++]=i;int iu=-1;for(int i=0;i<mm;i++)if(tt[i]==u)iu=i;vector<pair<int,int>> p(mm);mt19937 g(l+100*x);
      for(int tr=0;tr<4000&&!ok;tr++){unsigned oc=1u<<l;bool s=true;for(int i=0;i<mm&&s;i++){int tc=0;int cell;do{cell=g()%12;}while((oc>>cell&1||!(AL[tt[i]&3]>>cell&1))&&++tc<60);if(tc>=60)s=false;oc|=1u<<cell;p[i]={tt[i],cell};}if(!s)continue;
          if(!g_(t,p))continue;auto px=p;px.push_back({x,l});if(!g_(q,px))continue;int z=p[iu].second;vector<int> ds;if((u&3)==3)ds=kn[z];else for(int d=(u&3)?4:0;d<((u&3)?8:4);d++)for(int c2:ry[z][d]){if(oc>>c2&1)break;ds.push_back(c2);}
          for(int c2:ds)if(!(oc>>c2&1)){auto p2=p;p2[iu].second=c2;if(!g_(t,p2))continue;auto p3=p2;p3.push_back({x,l});if(g_(q,p3)){ok=true;break;}}}
      if(!ok){fail++;if(ex.size()<400){for(int e:t)ex+=char('0'+e);ex+="+"+to_string(x)+"@"+to_string(l)+" ";}}}}}return;}
   for(int e=0;e<=left;e++){t[k]=e;go(t,k+1,left-e);}t[k]=0;};T8 z{};go(z,0,mc);printf("no pair afterwards: %ld %s\n",nop,nx.c_str());printf("contents up to %d men: tests %ld fail %ld %s\n",mc,tests,fail,ex.c_str());}
