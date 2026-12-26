#include <bits/stdc++.h>
using namespace std;int BC;
bool fam[7][7][8];
// exists-carry check
bool okT(int a,int b,int c,int dA,int lA,int dI,int lI,int dN,int lN,string&why){
  for(int a2=0;a2<=dN&&a+a2<=BC;a2++)for(int b2=0;b2<=lN&&b+b2<=BC;b2++)for(int c2=0;a2+b2+c2<=dN+lN;c2++)for(int cls=0;cls<3;cls++){
    // cls 0: must keep a man that may stand on dark; 1: light; 2: nothing required
    if(cls==0&&a+c==0)continue;if(cls==1&&b+c==0)continue;bool ok=false;
    for(int la=0;la<=a&&!ok;la++)for(int lb=0;lb<=b&&!ok;lb++)for(int lc=0;lc<=c&&!ok;lc++){if(la+lb+lc+a2+b2+c2>6||la>dI||lb>lI||la+lb+lc>dI+lI)continue;if(cls==0&&la+lc==0)continue;if(cls==1&&lb+lc==0)continue;if(!fam[la+a2][lb+b2][lc+c2])continue;int ea=a-la,eb=b-lb,ec=c-lc;if(ea>dA||eb>lA||ea+eb+ec>dA+lA)continue;ok=true;}
    if(!ok){why="N'="+to_string(a2)+to_string(b2)+to_string(c2)+" cls"+to_string(cls);return false;}}
  return true;}
int main(){for(BC=3;BC<=5;BC++)for(int mode=1;mode<4;mode++){memset(fam,0,sizeof fam);
  string bad="033";for(int a=0;a<=BC;a++)for(int b=0;b<=BC;b++)for(int c=0;a+b+c<=6;c++)fam[a][b][c]=true; // all <=6 (BC=4 family of the empty window is complete, checked in gc6.txt)
  bool ch=true;string y,log;while(ch){ch=false;for(int a=0;a<=BC;a++)for(int b=0;b<=BC;b++)for(int c=0;a+b+c<=6;c++)if(fam[a][b][c]){bool ok=true;if(mode&1)ok=okT(a,b,c,2,1,4,5,1,2,y)&&okT(a,b,c,1,2,5,4,2,1,y);if(ok&&(mode&2))ok=okT(a,b,c,2,2,4,4,2,2,y);if(!ok){fam[a][b][c]=false;ch=true;log+=" "+to_string(a)+to_string(b)+to_string(c)+"("+y+")";}}}
  printf("BC %d mode %d removed:%s\n",BC,mode,log.substr(0,600).c_str());}}
