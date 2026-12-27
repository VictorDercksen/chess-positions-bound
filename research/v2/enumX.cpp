// all skeletons of the 17 king classes; verified ones are grouped by the numbers that determine the count.  usage: enumS index  -> vec_<index>.txt
#include "goods.hpp"
static int K_[2];struct Ln{int c,e,len;};static vector<Ln> L;static map<string,double> V,VC;static long nS=0,nG=0,nOK=0;static map<string,long> WH;static double orbit;
static void leaf(u64 occ,u64 emp,const unsigned char*nk,const unsigned char*mask){nS++;int g=pc(occ);if(g>26)return;
  static St Q;GS s=goodS(K_[0],K_[1],occ,nk);if(!s.ok){WH[s.why.substr(0,5)]++;return;}nOK++;
  u64 KK=1ull<<K_[0]|1ull<<K_[1],fr=~(occ|emp|KK);u64 Z=s.Z&fr,U=fr&~Z;
  map<int,int> G,O;for(u64 q=occ;q;q&=q-1){int z=lz(q);int m=mask[z];if(KNA[K_[0]]>>z&1)m&=~128;if(KNA[K_[1]]>>z&1)m&=~8;G[m*2+(DK>>z&1?0:1)]++;}
  for(u64 q=U;q;q&=q-1){int z=lz(q);int m=255;if(KNA[K_[0]]>>z&1)m&=~128;if(KNA[K_[1]]>>z&1)m&=~8;O[m*2+(DK>>z&1?0:1)]++;}
  int x[4]={0,0,0,0};/* knight squares in Z: hostile black N at king 0: dark, light; hostile white N at king 1 */for(int c=0;c<2;c++)for(u64 q=Z&KNA[K_[c]];q;q&=q-1)x[c*2+(DK>>lz(q)&1?0:1)]++;
  St S;S.K[0]=K_[0];S.K[1]=K_[1];S.F=occ;S.R=0;S.U=0;XF=0;regrowX(S);int nW=0;for(size_t i=0;i<S.w.size()&&nW<2;i++)for(size_t j=i+1;j<S.w.size();j++)if(!(WM[S.w[i]]&WM[S.w[j]])){nW=2;break;}if(nW<2)nW=1;
  u64 WW=0;if(nW==2){bool f=false;for(size_t i=0;i<S.w.size()&&!f;i++)for(size_t j=i+1;j<S.w.size();j++)if(!(WM[S.w[i]]&WM[S.w[j]])){WW=WM[S.w[i]]|WM[S.w[j]];f=true;break;}}else WW=WM[S.w[0]];
  char pre[300];int n=0;for(auto&t:G)n+=sprintf(pre+n,"%d:%d,",t.first,t.second);n+=sprintf(pre+n," ");for(auto&t:O)n+=sprintf(pre+n,"%d:%d,",t.first,t.second);n+=sprintf(pre+n,"-");char b[500];
  // checks: the last move was made by a free man m from t (cleared square, no knight square of a king, outside the two windows) to a square o where it attacks king c
  u64 NS=KNA[K_[0]]|KNA[K_[1]],T0=Z&~NS&~WW;int cnt[11][2]={};int cn2[2][2]={};for(int c=0;c<2;c++){for(int e=0;e<8;e++)for(int j=0;j<RL_[K_[c]][e];j++){int o=RAYS[K_[c]][e][j];u64 q=1ull<<o;if(!(emp&q)||(occ|KK)&q)break;for(int k=0;k<3;k++){if(k==1&&e>=4)continue;if(k==2&&e<4)continue;// from o back to t: slide over squares known to be empty
        int t=-1;for(int d=(k==2?4:0);d<(k==1?4:8)&&t<0;d++)for(int i=0;i<RL_[o][d];i++){int z=RAYS[o][d][i];u64 y=1ull<<z;if(T0&y){t=z;break;}if(!(emp&y)||((occ|KK)&y))break;}
        if(t<0)continue;int dk=DK>>t&1?0:1;int code=1+5*(1-c)+(k==0?0:k==1?1:2+dk);cnt[code][dk]++;}}
     for(u64 q=Z&KNA[K_[c]]&~KNA[K_[1-c]]&~WW;q;q&=q-1){int o=lz(q);u64 t=KNA[o]&T0;if(!t)continue;int dk=DK>>lz(t)&1?0:1;cn2[1-c][dk]++;}}
  auto put_=[&](map<string,double>&M,int zd,int zl,const int*y,int code,double w){int n=0;n=sprintf(b,"%s %d %d %d %d %d %d %d %d %d %d %d %d %d %d",pre,zd,zl,y[0],y[1],y[2],y[3],nW,s.m[0],s.m[1],s.h[0],s.h[1],s.o[0],s.o[1],code);M[b]+=w;};
  int zd=pc(Z&DK),zl=pc(Z&~DK);for(int k=1;k<=10;k++)for(int d=0;d<2;d++)if(cnt[k][d])put_(VC,zd-(d==0),zl-(d==1),x,k,orbit*cnt[k][d]);
  for(int m=0;m<2;m++)for(int d=0;d<2;d++)if(cn2[m][d]){int y[4]={x[0],x[1],x[2],x[3]};y[(1-m)*2+(1-d)]--;/* o has the other square colour and is a knight square of the attacked king */put_(VC,zd-1,zl-1,y,1+5*m+4,orbit*cn2[m][d]);}
  put_(V,zd,zl,x,0,orbit);}

static void rec(size_t i,u64 occ,u64 emp,unsigned char*nk,unsigned char*mask){if(i==L.size()){leaf(occ,emp,nk,mask);return;}auto&l=L[i];u64 e2=emp;for(int j=0;j<=l.len;j++){if(j==l.len){rec(i+1,occ,e2,nk,mask);break;}int z=RAYS[K_[l.c]][l.e][j];if(z==K_[1-l.c]){rec(i+1,occ,e2,nk,mask);break;}u64 b=1ull<<z;if(!(e2&b)){unsigned char n0=nk[z],m0=mask[z];int at=l.e<4?3:5;/* Q,R or Q,B */nk[z]|=1<<l.c;mask[z]&=~(l.c==0?at<<4:at);rec(i+1,occ|b,e2,nk,mask);nk[z]=n0;mask[z]=m0;}
    if(occ&b)break;e2|=b;}}
int main(int c,char**v){ini();ifstream f("pairs17.txt");vector<pair<int,int>> P;int a,b;while(f>>a>>b)P.push_back({a,b});int id=atoi(v[1]);a=P[id].first;b=P[id].second;K_[0]=a;K_[1]=b;set<int> orb;for(int g=0;g<8;g++)for(int s=0;s<2;s++){int x=symm(a,g),y=symm(b,g);if(s)swap(x,y);orb.insert(x*64+y);}orbit=orb.size();
 for(int i=0;i<2;i++)for(int e=0;e<8;e++)if(RL_[K_[i]][e])L.push_back({i,e,RL_[K_[i]][e]});unsigned char nk[64]={},mk[64];memset(mk,255,64);auto t=clock();rec(0,0,0,nk,mk);
 ofstream o("vecB_"+to_string(id)+".txt");for(auto&x:V)o<<x.first<<" "<<x.second<<"\n";ofstream oc("chk_"+to_string(id)+".txt");for(auto&x:VC)oc<<x.first<<" "<<x.second<<"\n";printf("%s%s skeletons %ld verified %ld vectors %zu check vectors %zu orbit %.0f time %.0f s;",nm(a).c_str(),nm(b).c_str(),nS,nOK,V.size(),VC.size(),orbit,(clock()-t)/1e6);for(auto&w:WH)printf(" %s %ld",w.first.c_str(),w.second);puts("");}
