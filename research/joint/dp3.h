// Two-king transfer matrix with double checks (condition C of REPORT.md). See dp.h for the simpler version.
// M = white = side that just moved, D = black. Sweep file by file, rank 0 upwards. Kings fixed.
#pragma once
#include <bits/stdc++.h>
#include "dray.h"
#ifndef REAL
#define REAL float
#endif
using namespace std;
struct Wt{double x,o,g,h;};
enum{S0,SP,SO,SG,SN,DNO,DNG,DOG3,DOG4,DOO,DGG,NFIN,NST=NFIN+26}; // final statuses, then 26 waiting ones (first piece of a double check)
// items: 0..7 near line (distance 1), 8..15 far line, 16..23 knight squares, 24,25 pawns
static const int LD[8][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{1,-1},{-1,1},{-1,-1}};
static const int NDx[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
struct DP{int F,R,DK;bool dbl;int mx,PM;int slack;int rshift=0;
 // block (a,b,f): cells (m,d), 0<=m<=mm, 0<=d<=dm, stride dm+1. Cells outside the budget may be filled, they are ignored at the end.
 struct Blk{int off,mm,dm,a,b,f;};vector<Blk> bl;vector<int> bid;int ncell=0;
 int bi(int a,int b,int f)const{return a>PM||b>PM||f>PM?-1:bid[(a*(PM+1)+b)*(PM+1)+f];}
 bool valid(int a,int b,int f,int m,int d)const{int ea=max(m-7,0),eb=max(d-7,0);return m<=mx&&d<=mx&&a+ea<=8&&b+eb<=8&&2+2*a+2*b+m+d+ea+eb<=slack+f;}
 int cell(int a,int b,int f,int m,int d)const{int i=bi(a,b,f);if(i<0)return -1;auto&B=bl[i];return m>B.mm||d>B.dm?-1:B.off+m*(B.dm+1)+d;}
 struct Mv{int s,d,rows,len,ss,ds;};struct Mvs{vector<Mv> id,M,D,P,p,pf;};vector<Mvs> mv; // per number of squares already swept
 DP(int F,int R,int DK,bool dbl,int PM,int mx,int slack,int=0):F(F),R(R),DK(DK),dbl(dbl),mx(mx),PM(PM),slack(slack){
  bid.assign((PM+1)*(PM+1)*(PM+1),-1);
  for(int a=0;a<=PM;a++)for(int b=0;b<=PM;b++)for(int f=0;f<=min(a,b);f++){int mm=-1,dm=-1;for(int m=0;m<=mx;m++)if(valid(a,b,f,m,0))mm=m;for(int d=0;d<=mx;d++)if(valid(a,b,f,0,d))dm=d;if(mm<0||dm<0)continue;
   bid[(a*(PM+1)+b)*(PM+1)+f]=bl.size();bl.push_back({ncell,mm,dm,a,b,f});ncell+=(mm+1)*(dm+1);}
  int T=F*R;mv.resize(T+1);
  for(int t=0;t<=T;t++)for(auto&A:bl){int left=t-A.a-A.b;if(left<0)continue;
   auto to=[&](vector<Mv>&v,int a2,int b2,int f2,int sm,int sd){int q=bi(a2,b2,f2);if(q<0)return;auto&B=bl[q];int r=min({A.mm,B.mm-sm,left})+1,l=min({A.dm,B.dm-sd,left})+1;if(r<=0||l<=0)return;
     Mv x{A.off,B.off+sm*(B.dm+1)+sd,r,l,A.dm+1,B.dm+1};if(x.ss==x.ds&&l==x.ss){x.len=l*r;x.rows=1;}v.push_back(x);};
   to(mv[t].id,A.a,A.b,A.f,0,0);to(mv[t].M,A.a,A.b,A.f,1,0);to(mv[t].D,A.a,A.b,A.f,0,1);to(mv[t].P,A.a+1,A.b,A.f,0,0);to(mv[t].p,A.a,A.b+1,A.f,0,0);if(A.f<min(A.a,A.b+1))to(mv[t].pf,A.a,A.b+1,A.f+1,0,0);}
 }
 typedef vector<REAL> Poly;struct St{int kmr,kmv,kdr,kdv,st,u,ep;};
 // en passant mode counts pairs (shape, pattern): file g with ranks 1,2 empty and P on rank 3, and p on rank 3 of file g-1 or g+1.
 // ep: 0 none; 1 p placed in this file, pattern file is next; 2 now in pattern file, partner was left; 3 now in pattern file, partner to come; 4 partner must come in this file; 5 done
 bool epmode=false; map<int,int> force; // force[f*R+r]=1: M officer (letter R), 2: D officer (letter R): neutral blockers, no class weight
 static int key(const St&s){return (((((((s.kmr<<1|s.kmv)<<3)|s.kdr)<<1|s.kdv)*NST+s.st)*8)+s.u)*6+s.ep;}
 double ops=0;int maxst=0;long long stsum=0;vector<Poly> pool;vector<int> freeL;
 static Item item(int i,char L){if(i<16)return {0,LD[i&7][0],LD[i&7][1],i>=8,L};if(i<24)return {1,NDx[i-16][0],NDx[i-16][1],false,'N'};return {2,i==24?-1:1,-1,false,'P'};}
 int canon[26];int comp[26][26]; // final status of an allowed pair, -1 if not allowed
 void setcomp(int f,int r){for(int i=0;i<26;i++)for(int j=0;j<26;j++){comp[i][j]=-1;if(!dbl||i==j)continue;if(i>=16&&j>=16)continue;if(i<16&&j<16&&(i&7)==(j&7))continue;
   auto let=[&](int k)->string{return k>=24?"P":k>=16?"N":(k&7)<4?"RQ":"BQ";};bool any=false,qq=false;for(char x:let(i))for(char y:let(j))if(okDouble(f,r,item(i,x),item(j,y))){any=true;if(x=='Q'&&y=='Q')qq=true;}
   if(!any)continue;auto cl=[&](int k){return k>=24?3:k>=16?2:(k&7)<4?0:1;};int a=cl(i),b=cl(j);if(a>b)swap(a,b);
   comp[i][j]=b==3?(a==0?SO:SG):b==2?(a==0?DNO:DNG):a!=b?(qq?DOG4:DOG3):a==0?DOO:DGG;}
  for(int i=0;i<26;i++){canon[i]=i;for(int j=0;j<i;j++)if(!memcmp(comp[i],comp[j],sizeof comp[i])){canon[i]=j;break;}}}
 vector<Poly> run(int kmf,int kmr,int kdf,int kdr,Wt wD,Wt wM){
  map<int,pair<St,int>> cur,nxt;setcomp(kdf,kdr+rshift);bool useful[26];for(int i=0;i<26;i++){useful[i]=false;for(int j=0;j<26;j++)useful[i]|=comp[i][j]>=0;}
  auto alloc=[&]{int i;if(freeL.size()){i=freeL.back();freeL.pop_back();fill(pool[i].begin(),pool[i].end(),(REAL)0);}else{i=pool.size();pool.emplace_back(ncell,0.);}return i;};
  {St s{0,0,0,0,S0,0,0};int i=alloc();pool[i][cell(0,0,0,0,0)]=1;cur[key(s)]={s,i};}
  int curr=0,t=0;
  auto emit=[&](St s,int src,const vector<Mv>&m_,double w_){s.u=min(s.u,max(0,R-2-curr));if(curr==R-1)s.kmv=s.kdv=0;int k=key(s);auto it=nxt.find(k);if(it==nxt.end())it=nxt.emplace(k,make_pair(s,alloc())).first;
   REAL*__restrict d=&pool[it->second.second][0];const REAL*__restrict a=&pool[src][0];REAL w=(REAL)w_;for(auto&m:m_){REAL*__restrict q=d+m.d;const REAL*__restrict p=a+m.s;for(int r=0;r<m.rows;r++,q+=m.ds,p+=m.ss)for(int i=0;i<m.len;i++)q[i]+=w*p[i];ops+=m.rows*m.len;}};
  int prev=-1;auto done=[&]{if(prev>=0)freeL.push_back(prev);prev=-1;cur.swap(nxt);nxt.clear();maxst=max(maxst,(int)cur.size());stsum+=cur.size();};
  typedef vector<pair<St,double>> Br;
  // an M man is seen by kd as item it: extend every branch. pawn: no weight when it does not check is impossible (a pawn there always checks)
  auto see=[&](Br&v,int it){int n=v.size();bool pw=it>=24;double nw=pw?0:it>=16?wM.h:(it&7)<4?wM.o:wM.g;Br o;
   for(int i=0;i<n;i++){St s=v[i].first;double w=v[i].second;if(nw!=0)o.push_back({s,w*nw});
    if(s.st==S0){St q=s;q.st=pw?SP:it>=16?SN:(it&7)<4?SO:SG;o.push_back({q,w});if(useful[it]){q.st=NFIN+canon[it];o.push_back({q,w});}}
    else if(s.st>=NFIN&&comp[s.st-NFIN][it]>=0){St q=s;q.st=comp[s.st-NFIN][it];o.push_back({q,w});}}
   v.swap(o);};
  auto lineIdx=[&](int dx,int dy){for(int i=0;i<8;i++)if(LD[i][0]==dx&&LD[i][1]==dy)return i;return -1;};
  auto sg=[](int x){return (x>0)-(x<0);};
  for(int f=0;f<F;f++){
   if(f==kmf+1||f==kdf+1||f>max(kmf,kdf)){ // open right lines, drop lines that have left the board
    for(auto&e:cur){St s=e.second.first;if(f==kmf+1)s.kmr=7;if(f==kdf+1)s.kdr=7;
     auto off=[&](int kf,int kr){int a=f-kf,q=0;if(a>0){if(kr+a>=R)q|=1;if(kr-a<0)q|=4;}return q;};s.kmr&=~off(kmf,kmr);s.kdr&=~off(kdf,kdr);if(f-kdf>DK)s.kdr=0;curr=0;s.u=0;
     auto it=nxt.find(key(s));if(it==nxt.end())nxt[key(s)]={s,e.second.second};else{REAL*d=&pool[it->second.second][0];const REAL*a=&pool[e.second.second][0];for(int i=0;i<ncell;i++)d[i]+=a[i];freeL.push_back(e.second.second);}}
    cur.swap(nxt);nxt.clear();}
   if(epmode){map<int,pair<St,int>> c2;vector<pair<St,int>> add;
    for(auto&e:cur){St s=e.second.first;if(s.ep==1)s.ep=2;else if(s.ep==3)s.ep=4;c2[key(s)]={s,e.second.second};if(s.ep==0&&f<F-1){s.ep=3;add.push_back({s,e.second.second});}}
    for(auto&e:add){int i=alloc();pool[i]=pool[e.second];c2[key(e.first)]={e.first,i};}cur.swap(c2);}
   for(int r=0;r<R;r++,t++){curr=r;const Mvs&V=mv[t];
    auto rayi=[&](int kf,int kr){if(f==kf)return -1;int a=abs(f-kf),b=r-kr;return b==a?0:b==0?1:b==-a?2:-1;};
    int im=rayi(kmf,kmr),id=rayi(kdf,kdr);int ddd=max(abs(f-kdf),abs(r-kdr));
    bool nm=abs(f-kmf)*abs(r-kmr)==2;int nd=-1;for(int i=0;i<8;i++)if(f-kdf==NDx[i][0]&&r-kdr==NDx[i][1])nd=i;
    double cM=((f+r-kdf-kdr)&1)?1/wM.x:wM.x,cD=((f+r-kmf-kmr)&1)?1/wD.x:wD.x;bool pawnok=r>0&&r<R-1;bool leftm=f<kmf,leftd=f<kdf;
    int li=(id>=0||f==kdf)&&ddd>0?lineIdx(sg(f-kdf),sg(r-kdr))+(ddd>1?8:0):-1;
    // empty V.id moves one square further: use t for the source limit
    for(auto&e:cur){const St s0=e.second.first;int src=e.second.second;if(prev>=0)freeL.push_back(prev);prev=src;
     if(((f==kmf&&r==kmr)||(f==kdf&&r==kdr))&&((r>=1&&r<=3&&(s0.ep==2||s0.ep==3))||(r==3&&s0.ep==4)))continue;
     if(f==kmf&&r==kmr){double w=1;if(s0.kmr&1)w*=wD.g;if(s0.kmr&2)w*=wD.o;if(s0.kmr&4)w*=wD.g;if(s0.kmv)w*=wD.o;St s=s0;s.kmr=0;s.kmv=1;if(id>=0)s.kdr&=~(1<<id);if(f==kdf)s.kdv=0;emit(s,src,V.id,w);continue;}
     if(f==kdf&&r==kdr){St s=s0;s.kdr=0;s.kdv=1;if(im>=0)s.kmr&=~(1<<im);if(f==kmf)s.kmv=0;Br v{{s,1.}};
       if(s0.kdr&1)see(v,8+lineIdx(-1,1));if(s0.kdr&2)see(v,8+lineIdx(-1,0));if(s0.kdr&4)see(v,8+lineIdx(-1,-1));if(s0.kdv)see(v,8+lineIdx(0,-1));
       for(auto&q:v)emit(q.first,src,V.id,q.second);continue;}
     auto kmA=[&](St&s,bool man,bool Doff,double&w){
       if(im>=0){int b=1<<im;if(leftm){if(man)s.kmr=Doff?s.kmr|b:s.kmr&~b;}else if((s.kmr&b)&&man){s.kmr&=~b;if(Doff)w*=im==1?wD.o:wD.g;}}
       if(f==kmf){if(r<kmr){if(man)s.kmv=Doff;}else if(s.kmv&&man){s.kmv=0;if(Doff)w*=wD.o;}}
       if(nm&&Doff)w*=wD.h;};
     auto kdA=[&](St&s,bool man,bool Moff)->int{ // item seen now, or -1
       if(li>=0&&ddd<=DK){bool out;
         if(f==kdf){if(r<kdr){if(man)s.kdv=Moff&&ddd>1;return (Moff&&ddd==1)?li:-1;}if(!s.kdv)return -1;out=man||ddd==DK;if(out)s.kdv=0;return Moff?li:-1;}
         int b=1<<id;if(leftd){if(man)s.kdr=(Moff&&ddd>1)?s.kdr|b:s.kdr&~b;return (Moff&&ddd==1)?li:-1;}
         if(!(s.kdr&b))return -1;out=man||ddd==DK;if(out)s.kdr&=~b;return Moff?li:-1;}
       if(nd>=0&&Moff)return 16+nd;return -1;};
     auto fo=force.find(f*R+r);if(fo!=force.end()){St s=s0;double w=1;kmA(s,true,false,w);kdA(s,true,false);emit(s,src,fo->second==1?V.M:V.D,1.);continue;}
     bool pat=s0.ep==2||s0.ep==3; bool needE=pat&&(r==1||r==2),needP=pat&&r==3,needp=s0.ep==4&&r==3;
     if(!needP&&!needp){St s=s0;double w=1;kmA(s,false,false,w);kdA(s,false,false);emit(s,src,V.id,1.);}
     if(needE)continue;
     if(pawnok){
       if(!needp){St s=s0;double w=1;kmA(s,true,false,w);kdA(s,true,false);s.u++;if(needP&&s0.ep==2)s.ep=5;Br v{{s,1.}};if(abs(f-kdf)==1&&r==kdr-1)see(v,f<kdf?24:25);for(auto&q:v)emit(q.first,src,V.P,q.second);}
       if(!needP&&!(abs(f-kmf)==1&&r==kmr+1)){St s=s0;double w=1;kmA(s,true,false,w);kdA(s,true,false);if(needp)s.ep=5;bool mat=s.u>0;if(mat)s.u--;emit(s,src,mat?V.pf:V.p,1.);
         if(epmode&&s0.ep==0&&r==3&&f<F-1){s.ep=1;emit(s,src,mat?V.pf:V.p,1.);}}}
     if(needP||needp)continue;
     {St s=s0;double w=cM;kmA(s,true,false,w);int c=kdA(s,true,true);Br v{{s,w}};if(c>=0)see(v,c);for(auto&q:v)emit(q.first,src,V.M,q.second);}
     {St s=s0;double w=cD;kmA(s,true,true,w);kdA(s,true,false);emit(s,src,V.D,w);}
    }
    done();}
   {auto c2=map<int,pair<St,int>>();for(auto&e:cur){St s=e.second.first;s.u=0;c2[key(s)]={s,e.second.second};}cur.swap(c2);}
  }
  vector<Poly> out(NFIN,Poly(ncell,0.));for(auto&e:cur){if(e.second.first.st<NFIN&&e.second.first.ep==(epmode?5:0)){REAL*o=&out[e.second.first.st][0];const REAL*a=&pool[e.second.second][0];for(int i=0;i<ncell;i++)o[i]+=a[i];}freeL.push_back(e.second.second);}
  return out;}
};
