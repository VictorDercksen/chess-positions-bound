#pragma once
// typed windows. cells 0..11 (x=s%4,y=s/4). open: cells that may be passed; al[k]: cells where kind k may stop. kinds 0 Q 1 R 2 Bd 3 Bl 4 N0 5 N1
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;
struct TP{unsigned op;unsigned q,o,d,n0,n1;int par;// op: not blocked; q: stop cells for Q; o: for R; d: for B; n0,n1 for knights
 bool operator==(const TP&t)const{return op==t.op&&q==t.q&&o==t.o&&d==t.d&&n0==t.n0&&n1==t.n1&&par==t.par;}};
struct TH{size_t operator()(const TP&p)const{u64 h=p.op|(u64)p.q<<12|(u64)p.o<<24|(u64)p.d<<36|(u64)p.par<<48,g=p.n0|(u64)p.n1<<12;h^=g*0x94d049bb133111ebull;h*=0x9e3779b97f4a7c15ull;h^=h>>29;h*=0xbf58476d1ce4e5b9ull;return h^h>>32;}};
#ifndef KM
#define KM 4
#endif
static vector<array<int,3>> TR;static int TI[7][7][7];
struct Fam{u64 f;unsigned z[6];};// f: contents (dark bishops, light bishops, others) that pass; z[k]: allowed cells outside the main component of kind k
static int Dw[8][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{-1,-1},{1,-1},{-1,1}};static int KNw[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
static vector<int> RY[12][8],KT[12];
static void initw(){for(int s=0;s<12;s++){int x=s%4,y=s/4;for(int d=0;d<8;d++){int X=x+Dw[d][0],Y=y+Dw[d][1];while(X>=0&&Y>=0&&X<4&&Y<3){RY[s][d].push_back(Y*4+X);X+=Dw[d][0];Y+=Dw[d][1];}}for(auto&k:KNw){int X=x+k[0],Y=y+k[1];if(X>=0&&Y>=0&&X<4&&Y<3)KT[s].push_back(Y*4+X);}}
 memset(TI,-1,sizeof TI);for(int n=0;n<=KM;n++)for(int a=0;a<=n&&a<=4;a++)for(int b=0;a+b<=n&&b<=4;b++){TI[a][b][n-a-b]=TR.size();TR.push_back({a,b,n-a-b});}}
struct PatC{unsigned al[6];unsigned open;};
static unsigned mv(const PatC&c,int k,int s,unsigned occ){unsigned r=0;if(k>=4){for(int t:KT[s])if(c.al[k]>>t&1&&!(occ>>t&1))r|=1u<<t;return r;}
  int a=k==0||k==1?0:4,b=k==1?4:8;for(int d=a;d<b;d++)for(int t:RY[s][d]){if(!(c.open>>t&1)||occ>>t&1)break;if(c.al[k]>>t&1)r|=1u<<t;}return r;}
static vector<unsigned char> pcomp;static vector<int> pstk;
static bool conn(const PatC&c,const int*kd,int m){static const int pw[7]={1,12,144,1728,20736,248832,2985984};int T=pw[m];if((int)pcomp.size()<T)pcomp.resize(T);fill(pcomp.begin(),pcomp.begin()+T,0);
  long long total=0;int first=-1;function<void(int,unsigned,int)> en=[&](int i,unsigned occ,int id){if(i==m){total++;if(first<0)first=id;return;}for(unsigned a=c.al[kd[i]]&~occ;a;a&=a-1){int s=__builtin_ctz(a);en(i+1,occ|1u<<s,id+s*pw[i]);}};
  en(0,0,0);if(total<=1)return true;pstk.clear();pstk.push_back(first);pcomp[first]=1;long long got=0;int p[6];
  auto push=[&](int id){if(!pcomp[id]){pcomp[id]=1;pstk.push_back(id);}};
  while(!pstk.empty()){int id=pstk.back();pstk.pop_back();got++;int z=id;unsigned occ=0;for(int i=0;i<m;i++){p[i]=z%12;z/=12;occ|=1u<<p[i];}
    for(int i=0;i<m;i++){for(unsigned a=mv(c,kd[i],p[i],occ&~(1u<<p[i]));a;a&=a-1){int t=__builtin_ctz(a);push(id+(t-p[i])*pw[i]);}
      if(i+1<m&&kd[i]==kd[i+1])push(id+(p[i+1]-p[i])*pw[i]+(p[i]-p[i+1])*pw[i+1]);}}
  return got==total;}
static unordered_map<TP,Fam,TH> FM;
static const Fam& famOf(const TP&p){auto it=FM.find(p);if(it!=FM.end())return it->second;PatC c;c.open=p.op;unsigned dk=0;for(int s=0;s<12;s++)if((((s%4)+(s/4)+p.par)&1)==0)dk|=1u<<s;
  c.al[0]=p.q;c.al[1]=p.o;c.al[2]=p.d&dk;c.al[3]=p.d&~dk;c.al[4]=p.n0;c.al[5]=p.n1;Fam r;r.f=1;
  for(int k=0;k<6;k++){unsigned left=c.al[k],best=0;while(left){unsigned q=left&-left,seen=q;while(q){int s=__builtin_ctz(q);q&=q-1;unsigned n=mv(c,k,s,0)&~seen;seen|=n;q|=n;}if(__builtin_popcount(seen)>__builtin_popcount(best))best=seen;left&=~seen;}
    if(__builtin_popcount(best)<2)best=0;r.z[k]=c.al[k]&~best;c.al[k]=best;}
  bool six=c.al[4]!=c.al[5];
  for(size_t t=1;t<TR.size();t++){int a=TR[t][0],b=TR[t][1],o=TR[t][2];
    if((a&&!(r.f>>TI[a-1][b][o]&1))||(b&&!(r.f>>TI[a][b-1][o]&1))||(o&&!(r.f>>TI[a][b][o-1]&1)))continue;
    bool ok=(!a||c.al[2])&&(!b||c.al[3]);if(o)for(int k:{0,1,4,5})ok=ok&&c.al[k];
    int m=a+b+o,kd[6];for(int i=0;i<a;i++)kd[i]=2;for(int i=0;i<b;i++)kd[a+i]=3;
    for(int n0=o;n0>=0&&ok;n0--)for(int n1=(six?o-n0:0);n1>=0&&ok;n1--)for(int R=o-n0-n1;R>=0&&ok;R--){int i=a+b;for(int j=0;j<n0;j++)kd[i++]=4;for(int j=0;j<n1;j++)kd[i++]=5;for(int j=0;j<R;j++)kd[i++]=1;while(i<m)kd[i++]=0;if(!conn(c,kd,m))ok=false;}
    if(ok)r.f|=1ull<<t;}
  return FM[p]=r;}
