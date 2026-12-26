// Brute force test of the region lemma on a 4x4 region (optionally with a blocked square): all placements of distinguishable men; all placements that
// have a start window (free 3x4 window of the RL system, <=5 men, <=3 bishops per colour) must lie in ONE component of the exact move graph.
#include "rl.hpp"
static int cls[8],m;static int Dd[8][2]={{1,0},{1,1},{0,1},{-1,1},{-1,0},{-1,-1},{0,-1},{1,-1}},Kk[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
int main(int c,char**v){load("gc6b.txt");m=atoi(v[1]);int obs=atoi(v[2]),reps=atoi(v[3]);mt19937 rng(atoi(v[4]));u64 R=0;for(int y=0;y<4;y++)for(int x=0;x<4;x++)if(y*4+x!=obs)R|=1ull<<(y*8+x);
 RLres r=RL(R,m,false);printf("region %d squares, RL core %d serves %d, windows %zu\n",pc(R),pc(r.R),r.amax,r.fw.size());if(!r.ok||r.amax<m||r.R!=R){puts("RL does not claim this case");return 0;}
 vector<unsigned> W;for(auto&p:r.fw)if(startWin(r,WN[p.first].mask)){unsigned w=0;for(int s=0;s<16;s++)if(WN[p.first].mask>>((s/4)*8+s%4)&1)w|=1u<<s;W.push_back(w);}
 size_t T=1;for(int i=0;i<m;i++)T*=16;vector<unsigned char> seen(T);vector<unsigned> st;
 for(int rep=0;rep<reps;rep++){int d=0,l=0;for(int i=0;i<m;i++){do cls[i]=rng()%5;while((cls[i]==2&&d>=4)||(cls[i]==3&&l>=4));d+=cls[i]==2;l+=cls[i]==3;}
   fill(seen.begin(),seen.end(),0);auto dec=[&](size_t x,int*p,unsigned&oc){oc=obs>=0?1u<<obs:0;for(int k=0;k<m;k++){p[k]=x&15;x>>=4;if(oc>>p[k]&1)return false;oc|=1u<<p[k];int col=(p[k]%4+p[k]/4)&1;if((cls[k]==2&&col)||(cls[k]==3&&!col))return false;}return true;};
   auto start=[&](int*p){for(unsigned w:W){int n=0,a=0,b=0;for(int k=0;k<m;k++)if(w>>p[k]&1){n++;a+=cls[k]==2;b+=cls[k]==3;}if(n<=5&&a<=3&&b<=3)return true;}return false;};
   long tot=0,first=0,comps=0,outside=0;int p[8];unsigned oc;
   for(size_t x=0;x<T;x++){if(!dec(x,p,oc))continue;tot++;if(!start(p))continue;first++;if(seen[x])continue;comps++;st.clear();st.push_back(x);seen[x]=1;while(!st.empty()){size_t y=st.back();st.pop_back();dec(y,p,oc);for(int k=0;k<m;k++){int s=p[k];auto go=[&](int t){size_t z=y+((size_t)t<<(4*k))-((size_t)s<<(4*k));if(!seen[z]){seen[z]=1;st.push_back(z);}};
        if(cls[k]==4){for(auto&e:Kk){int X=s%4+e[0],Y=s/4+e[1];if((X|Y)&~3)continue;int t=Y*4+X;if(oc>>t&1)continue;go(t);}}else for(int q=cls[k]>=2;q<8;q+=cls[k]?2:1){int X=s%4,Y=s/4;while(1){X+=Dd[q][0];Y+=Dd[q][1];if((X|Y)&~3)break;int t=Y*4+X;if(oc>>t&1)break;go(t);}}}}}
   for(int k=0;k<m;k++)putchar("QRdlN"[cls[k]]);printf(": placements %ld, with start window %ld, components meeting them %ld %s\n",tot,first,comps,comps==1?"OK":"**FAIL**");fflush(stdout);}}
