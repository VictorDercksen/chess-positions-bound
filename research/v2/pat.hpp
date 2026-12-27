#pragma once
// window patterns.  cells 0..11, x=s%4,y=s/4.  U usable, P pass-only, rest blocked. n0,n1: usable cells forbidden for knights of colour 0,1. par: colour of cell 0
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;
struct Pat{unsigned U,P,n0,n1;int par;bool operator==(const Pat&o)const{return U==o.U&&P==o.P&&n0==o.n0&&n1==o.n1&&par==o.par;}};
struct PH{size_t operator()(const Pat&p)const{u64 h=p.U|(u64)p.P<<12|(u64)p.n0<<24|(u64)p.n1<<36|(u64)p.par<<48;h*=0x9e3779b97f4a7c15ull;h^=h>>29;h*=0xbf58476d1ce4e5b9ull;return h^h>>32;}};
struct Cap{int k;unsigned zb,zn0,zn1;};// k: all contents of at most k men are connected (all placements avoiding the z cells); zb cells isolated for bishops, zn for knights
static int Dw[8][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{-1,-1},{1,-1},{-1,1}};static int KNw[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
static vector<int> RY[12][8],KT[12];static bool pinit=false;
static void initpat(){if(pinit)return;pinit=true;for(int s=0;s<12;s++){int x=s%4,y=s/4;for(int d=0;d<8;d++){int X=x+Dw[d][0],Y=y+Dw[d][1];while(X>=0&&Y>=0&&X<4&&Y<3){RY[s][d].push_back(Y*4+X);X+=Dw[d][0];Y+=Dw[d][1];}}for(auto&k:KNw){int X=x+k[0],Y=y+k[1];if(X>=0&&Y>=0&&X<4&&Y<3)KT[s].push_back(Y*4+X);}}}
// kinds 0 Q 1 R 2 Bd 3 Bl 4 N0 5 N1
struct PatC{unsigned al[6];unsigned U,open;};
static unsigned mv(const PatC&c,int k,int s,unsigned occ){// occ = other men; destinations
  unsigned r=0;if(k>=4){for(int t:KT[s])if(c.al[k]>>t&1&&!(occ>>t&1))r|=1u<<t;return r;}
  int a=k==0||k==1?0:4,b=k==1?4:8;for(int d=a;d<b;d++)for(int t:RY[s][d]){if(!(c.open>>t&1)||occ>>t&1)break;if(c.al[k]>>t&1)r|=1u<<t;}return r;}
static vector<int> pcomp;static vector<int> pstk;
static bool conn(const PatC&c,const int*kd,int m){int pw[6]={1,12,144,1728,20736,248832};int T=pw[m];if((int)pcomp.size()<T)pcomp.resize(T);fill(pcomp.begin(),pcomp.begin()+T,0);
  // first placement, count of placements (identical men in increasing order are not merged; we require connection up to permutation of identical men)
  long long total=0;int first=-1;function<void(int,unsigned,int)> en=[&](int i,unsigned occ,int id){if(i==m){total++;if(first<0)first=id;return;}for(unsigned a=c.al[kd[i]]&~occ;a;a&=a-1){int s=__builtin_ctz(a);en(i+1,occ|1u<<s,id+s*pw[i]);}};
  en(0,0,0);if(total<=1)return true;pstk.clear();pstk.push_back(first);pcomp[first]=1;long long got=0;int p[6];
  auto push=[&](int id){if(!pcomp[id]){pcomp[id]=1;pstk.push_back(id);}};
  while(!pstk.empty()){int id=pstk.back();pstk.pop_back();got++;int z=id;unsigned occ=0;for(int i=0;i<m;i++){p[i]=z%12;z/=12;occ|=1u<<p[i];}
    for(int i=0;i<m;i++){for(unsigned a=mv(c,kd[i],p[i],occ&~(1u<<p[i]));a;a&=a-1){int t=__builtin_ctz(a);push(id+(t-p[i])*pw[i]);}
      if(i+1<m&&kd[i]==kd[i+1])push(id+(p[i+1]-p[i])*pw[i]+(p[i]-p[i+1])*pw[i+1]);}}
  return got==total;}
static unordered_map<Pat,Cap,PH> CM;
static int KMAX=5;
static Cap capOf(const Pat&p){auto it=CM.find(p);if(it!=CM.end())return it->second;initpat();PatC c;c.U=p.U;c.open=p.U|p.P;unsigned dk=0;for(int s=0;s<12;s++)if((((s%4)+(s/4)+p.par)&1)==0)dk|=1u<<s;
  c.al[0]=c.al[1]=p.U;c.al[2]=p.U&dk;c.al[3]=p.U&~dk;c.al[4]=p.U&~p.n0;c.al[5]=p.U&~p.n1;Cap r={0,0,0,0};
  for(int k=2;k<6;k++){// drop cells not in the largest single-man component
    unsigned left=c.al[k],best=0;while(left){unsigned q=left&-left,seen=q;while(q){int s=__builtin_ctz(q);q&=q-1;unsigned n=mv(c,k,s,0)&~seen;seen|=n;q|=n;}if(__builtin_popcount(seen)>__builtin_popcount(best))best=seen;left&=~seen;}
    if(__builtin_popcount(best)<2)best=0;
    unsigned z=c.al[k]&~best;if(k<4)r.zb|=z;else if(k==4)r.zn0=z;else r.zn1=z;c.al[k]=best;}
  // rook/queen graph must be connected as well
  {unsigned seen=p.U&-p.U,q=seen;while(q){int s=__builtin_ctz(q);q&=q-1;unsigned n=mv(c,1,s,0)&~seen;seen|=n;q|=n;}if(seen!=p.U||!p.U){CM[p]=r;return r;}}
  bool six=c.al[4]!=c.al[5];int u=__builtin_popcount(p.U);int kd[6];
  for(int m=1;m<=KMAX&&m<u;m++){bool ok=true;static const int ordr[6]={4,2,3,5,1,0};function<void(int,int)> go=[&](int i,int st){if(!ok)return;if(i==m){int b2=0,b3=0;int nq=0;unsigned used=0;for(int j=0;j<m;j++){b2+=kd[j]==2;b3+=kd[j]==3;nq+=kd[j]==0;}(void)used;if(b2>4||b3>4)return;if(!conn(c,kd,m))ok=false;return;}for(int j=st;j<6;j++){int k=ordr[j];if(k==5&&!six)continue;kd[i]=k;if(!c.al[k])continue;go(i+1,j);if(!ok)return;}};
    go(0,0);if(!ok)break;r.k=m;}
  CM[p]=r;return r;}
