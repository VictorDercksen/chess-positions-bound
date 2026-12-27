// all skeletons of the 17 king classes; verified ones are grouped by the numbers that determine the count.  usage: enumS index  -> vec_<index>.txt
#include "goods.hpp"
static int K_[2];struct Ln{int c,e,len;};static vector<Ln> L;static map<string,double> V;static long nS=0,nG=0,nOK=0;static map<string,long> WH;static double orbit;
static void leaf(u64 occ,u64 emp,const unsigned char*nk,const unsigned char*mask){nS++;int g=pc(occ);if(g>26)return;
  static St Q;GS s=goodS(K_[0],K_[1],occ,nk);if(!s.ok){WH[s.why.substr(0,5)]++;return;}nOK++;
  u64 KK=1ull<<K_[0]|1ull<<K_[1],fr=~(occ|emp|KK);u64 Z=s.Z&fr,U=fr&~Z;
  map<int,int> G,O;for(u64 q=occ;q;q&=q-1){int z=lz(q);int m=mask[z];if(KNA[K_[0]]>>z&1)m&=~128;if(KNA[K_[1]]>>z&1)m&=~8;G[m*2+(DK>>z&1?0:1)]++;}
  for(u64 q=U;q;q&=q-1){int z=lz(q);int m=255;if(KNA[K_[0]]>>z&1)m&=~128;if(KNA[K_[1]]>>z&1)m&=~8;O[m*2+(DK>>z&1?0:1)]++;}
  int x[4]={0,0,0,0};/* knight squares in Z: hostile black N at king 0: dark, light; hostile white N at king 1 */for(int c=0;c<2;c++)for(u64 q=Z&KNA[K_[c]];q;q&=q-1)x[c*2+(DK>>lz(q)&1?0:1)]++;
  St S;S.K[0]=K_[0];S.K[1]=K_[1];S.F=occ;S.R=0;S.U=0;XF=0;regrowX(S);int nW=0;for(size_t i=0;i<S.w.size()&&nW<2;i++)for(size_t j=i+1;j<S.w.size();j++)if(!(WM[S.w[i]]&WM[S.w[j]])){nW=2;break;}if(nW<2)nW=1;
  char b[400];int n=0;for(auto&t:G)n+=sprintf(b+n,"%d:%d,",t.first,t.second);n+=sprintf(b+n," ");for(auto&t:O)n+=sprintf(b+n,"%d:%d,",t.first,t.second);n+=sprintf(b+n,"- %d %d %d %d %d %d %d %d %d %d %d %d %d",pc(Z&DK),pc(Z&~DK),x[0],x[1],x[2],x[3],nW,s.m[0],s.m[1],s.h[0],s.h[1],s.o[0],s.o[1]);V[b]+=orbit;}
static void rec(size_t i,u64 occ,u64 emp,unsigned char*nk,unsigned char*mask){if(i==L.size()){leaf(occ,emp,nk,mask);return;}auto&l=L[i];u64 e2=emp;for(int j=0;j<=l.len;j++){if(j==l.len){rec(i+1,occ,e2,nk,mask);break;}int z=RAYS[K_[l.c]][l.e][j];if(z==K_[1-l.c]){rec(i+1,occ,e2,nk,mask);break;}u64 b=1ull<<z;if(!(e2&b)){unsigned char n0=nk[z],m0=mask[z];int at=l.e<4?3:5;/* Q,R or Q,B */nk[z]|=1<<l.c;mask[z]&=~(l.c==0?at<<4:at);rec(i+1,occ|b,e2,nk,mask);nk[z]=n0;mask[z]=m0;}
    if(occ&b)break;e2|=b;}}
int main(int c,char**v){ini();ifstream f("pairs17.txt");vector<pair<int,int>> P;int a,b;while(f>>a>>b)P.push_back({a,b});int id=atoi(v[1]);a=P[id].first;b=P[id].second;K_[0]=a;K_[1]=b;set<int> orb;for(int g=0;g<8;g++)for(int s=0;s<2;s++){int x=symm(a,g),y=symm(b,g);if(s)swap(x,y);orb.insert(x*64+y);}orbit=orb.size();
 for(int i=0;i<2;i++)for(int e=0;e<8;e++)if(RL_[K_[i]][e])L.push_back({i,e,RL_[K_[i]][e]});unsigned char nk[64]={},mk[64];memset(mk,255,64);auto t=clock();rec(0,0,0,nk,mk);
 ofstream o("vec_"+to_string(id)+".txt");for(auto&x:V)o<<x.first<<" "<<x.second<<"\n";printf("%s%s skeletons %ld verified %ld vectors %zu orbit %.0f time %.0f s;",nm(a).c_str(),nm(b).c_str(),nS,nOK,V.size(),orbit,(clock()-t)/1e6);for(auto&w:WH)printf(" %s %ld",w.first.c_str(),w.second);puts("");}
