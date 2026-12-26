// Two-king transfer matrix. Board F files x R ranks, swept file by file. M = white = side that just moved, D = black.
// km: every line, no attack by D allowed. kd: lines followed up to distance DK, at most one attacker by M.
// Officer = N,B,R,Q. A shape symbol is one of: empty, P(M), p(D), M officer, D officer (kings are fixed).
// weight of a shape = product over officers of colour tilt * class factor; polynomial in (pM,pD,f,mM,mD).
#pragma once
#ifndef REAL
#define REAL float
#endif
#include <bits/stdc++.h>
using namespace std;
struct Wt{double x,o,g,h;}; // colour tilt (x on squares of the relevant king's colour, 1/x otherwise), first on orth line, first on diagonal, knight
enum{S0,SP,SO,SG,SN,NST};   // status: no check, pawn check, check on orth line (letter R,Q), on diagonal (B,Q), knight
struct DP{int F,R,DK;int maxM,maxD; // officers max
 // cells: rows (pM,pD,f,mM) with mD range
 int PM;struct Row{int off,len;};vector<Row> rows;int ncell=0; vector<int> rid;int capAll;
 int ri(int a,int b,int f,int m)const{return rid[((a*(PM+1)+b)*(PM+1)+f)*(maxM+1)+m];}
 struct Mv{int s,d,n;};vector<Mv> mvM,mvD,mvP,mvp,mvpf; // vector moves (source offset,dest offset,length)
 int slack; // board men budget: men + pawns + min excess <= slack + f
 DP(int F,int R,int DK,int PM,int mx,int slack):F(F),R(R),DK(DK),maxM(mx),maxD(mx),PM(PM),slack(slack){
  rid.assign((PM+1)*(PM+1)*(PM+1)*(mx+1),-1);
  for(int a=0;a<=PM;a++)for(int b=0;b<=PM;b++)for(int f=0;f<=min(a,b);f++)for(int m=0;m<=mx;m++){int ea=max(m-7,0);if(a+ea>8)continue;int len=0;for(int d=0;d<=mx;d++){int eb=max(d-7,0);if(b+eb>8)break;if(2+2*a+2*b+m+d+ea+eb>slack+f)break;len=d+1;}
   if(!len)continue;rid[((a*(PM+1)+b)*(PM+1)+f)*(mx+1)+m]=rows.size();rows.push_back({ncell,len});ncell+=len;}
  for(int a=0;a<=PM;a++)for(int b=0;b<=PM;b++)for(int f=0;f<=min(a,b);f++)for(int m=0;m<=mx;m++){int r=ri(a,b,f,m);if(r<0)continue;auto&A=rows[r];
   auto to=[&](vector<Mv>&v,int a2,int b2,int f2,int m2,int sh){if(a2>PM||b2>PM||m2>mx)return;int q=ri(a2,b2,f2,m2);if(q<0)return;auto&B=rows[q];int n=min(A.len,B.len-sh);if(n>0)v.push_back({A.off,B.off+sh,n});};
   to(mvM,a,b,f,m+1,0);to(mvD,a,b,f,m,1);to(mvP,a+1,b,f,m,0);to(mvp,a,b+1,f,m,0);if(f<min(a,b+1))to(mvpf,a,b+1,f+1,m,0);}
 }
 typedef vector<REAL> Poly;
 // note: a cell pruned by the budget can become valid again only through f+1 (matching), which comes with a new black pawn (+2 -1): never.
 struct St{int kmr,kmv,kdr,kdv,st,u;}; // 3-bit ray masks, vertical bits, status, unmatched white pawns
 static int key(const St&s){return ((((((s.kmr<<1|s.kmv)<<3)|s.kdr)<<1|s.kdv)*NST+s.st)*8)+s.u;}
 long long ops=0;int maxst=0;long long stsum=0;
 // result: per status polynomial
 vector<Poly> run(int kmf,int kmr,int kdf,int kdr,Wt wD,Wt wM){
  vector<Poly> pool;vector<int> freeL;map<int,pair<St,int>> cur,nxt;
  auto alloc=[&]{int i;if(freeL.size()){i=freeL.back();freeL.pop_back();fill(pool[i].begin(),pool[i].end(),(REAL)0);}else{i=pool.size();pool.emplace_back(ncell,0.);}return i;};
  {St s{0,0,0,0,S0,0};int i=alloc();pool[i][rows[ri(0,0,0,0)].off]=1;cur[key(s)]={s,i};}
  int curr=0;auto emit=[&](St s,int src,const vector<Mv>*mv,double w_){s.u=min(s.u,max(0,R-2-curr));if(curr==R-1){s.kmv=s.kdv=0;}int k=key(s);auto it=nxt.find(k);if(it==nxt.end())it=nxt.emplace(k,make_pair(s,alloc())).first;REAL*__restrict d=&pool[it->second.second][0];const REAL*__restrict a=&pool[src][0];REAL w=(REAL)w_;
   if(!mv){for(int i=0;i<ncell;i++)d[i]+=w*a[i];ops+=ncell;}else for(auto&m:*mv){REAL*__restrict q=d+m.d;const REAL*__restrict p=a+m.s;for(int i=0;i<m.n;i++)q[i]+=w*p[i];ops+=m.n;}};
  auto swapin=[&]{for(auto&e:cur)freeL.push_back(e.second.second);cur.swap(nxt);nxt.clear();maxst=max(maxst,(int)cur.size());stsum+=cur.size();};
  // branch over the status alternatives for an M officer of class c (0 orth,1 diag,2 knight) seen by kd
  auto mcls=[&](St s,int src,const vector<Mv>*mv,double w,int c){emit(s,src,mv,w*(c==0?wM.o:c==1?wM.g:wM.h));if(s.st==S0){s.st=c==0?SO:c==1?SG:SN;emit(s,src,mv,w);}};
  for(int f=0;f<F;f++){
   // start of file: reset per-file items
   for(auto&e:cur){curr=0;St s=e.second.first;s.u=0;if(f==kmf+1)s.kmr=7;if(f==kdf+1)s.kdr=7;if(f==kmf+1)s.kmv=0;if(f==kdf+1)s.kdv=0;
     auto off=[&](int kf,int kr){int a=f-kf,q=0;if(a>0){if(kr+a>=R)q|=1;if(kr-a<0)q|=4;}return q;};
     s.kmr&=~off(kmf,kmr);s.kdr&=~off(kdf,kdr);if(f-kdf>DK)s.kdr=0;
     nxt.count(key(s))?(emit(s,e.second.second,nullptr,1.),0):(nxt[key(s)]={s,alloc()},emit(s,e.second.second,nullptr,1.),0);}
   swapin();
   for(int r=0;r<R;r++){curr=r;
    // ray index of (f,r) for each king: 0 up-diag,1 rank,2 down-diag (by rank offset sign), -1 none
    auto rayi=[&](int kf,int kr){if(f==kf)return -1;int a=abs(f-kf),b=r-kr;return b==a?0:b==0?1:b==-a?2:-1;};
    int im=rayi(kmf,kmr),id=rayi(kdf,kdr);int ddm=max(abs(f-kmf),abs(r-kmr)),ddd=max(abs(f-kdf),abs(r-kdr));
    bool nm=abs(f-kmf)*abs(r-kmr)==2,nd=abs(f-kdf)*abs(r-kdr)==2;
    double cM=((f+r-kdf-kdr)&1)?1/wM.x:wM.x,cD=((f+r-kmf-kmr)&1)?1/wD.x:wD.x;
    bool pawnok=r>0&&r<R-1;(void)ddm;
    for(auto&e:cur){const St s0=e.second.first;int src=e.second.second;
     if(f==kmf&&r==kmr){ // place km: close left rays, vertical below
       double w=1;if(s0.kmr&1)w*=wD.g;if(s0.kmr&2)w*=wD.o;if(s0.kmr&4)w*=wD.g;if(s0.kmv)w*=wD.o;
       St s=s0;s.kmr=0;s.kmv=1;s.u=0+s0.u;
       // km blocks a line of kd
       if(id>=0){if(f<kdf)s.kdr&=~(1<<id);else s.kdr&=~(1<<id);}
       if(f==kdf)s.kdv=0; // below kd: nearest is km; above: blocked
       emit(s,src,nullptr,w);continue;}
     if(f==kdf&&r==kdr){ // place kd: resolve left rays and vertical below: each set bit is an M officer that is first on the line
       vector<pair<St,double>> v;St s=s0;s.kdr=0;s.kdv=1;
       if(im>=0)s.kmr&=~(1<<im);if(f==kmf)s.kmv=0;
       v.push_back({s,1.});
       auto res=[&](int c){int n=v.size();for(int i=0;i<n;i++){St t=v[i].first;double w=v[i].second;v[i].second*=c?wM.g:wM.o;if(t.st==S0){t.st=c?SG:SO;v.push_back({t,w});}}};
       if(s0.kdr&1)res(1);if(s0.kdr&2)res(0);if(s0.kdr&4)res(1);if(s0.kdv)res(0);
       for(auto&q:v)emit(q.first,src,nullptr,q.second);continue;}
     bool leftm=f<kmf,leftd=f<kdf;
     // helper: state after a man of type t (0 pawn,1 M officer,2 D officer) or none, on the lines
     // km lines
     auto kmAfter=[&](St&s,bool man,bool Doff,double&w){ // returns weight factor for a D officer
       if(im>=0){int b=1<<im;if(leftm){if(man)s.kmr=Doff?s.kmr|b:s.kmr&~b;}else if(s.kmr&b){if(man){s.kmr&=~b;if(Doff)w*=im==1?wD.o:wD.g;}}}
       if(f==kmf){if(r<kmr){if(man)s.kmv=Doff;}else if(s.kmv&&man){s.kmv=0;if(Doff)w*=wD.o;}}
       if(nm&&Doff)w*=wD.h;};
     auto kdAfter=[&](St&s,bool man,bool Moff)->int{ // returns class seen now by kd: -1 none,0 orth,1 diag,2 knight
       int c=-1;if(id>=0&&ddd<=DK){int b=1<<id;if(leftd){if(man)s.kdr=Moff?s.kdr|b:s.kdr&~b;}else if(s.kdr&b){if(man){s.kdr&=~b;if(Moff)c=id==1?0:1;}else if(ddd==DK)s.kdr&=~b;}}
       if(f==kdf&&ddd<=DK){if(r<kdr){if(man)s.kdv=Moff;}else if(s.kdv){if(man){s.kdv=0;if(Moff)c=0;}else if(ddd==DK)s.kdv=0;}}
       if(nd&&Moff)c=2;return c;};
     {St s=s0;double w=1;kmAfter(s,false,false,w);kdAfter(s,false,false);emit(s,src,nullptr,1.);}
     if(pawnok){ // white pawn (M)
       {St s=s0;double w=1;kmAfter(s,true,false,w);kdAfter(s,true,false);s.u++;bool chk=abs(f-kdf)==1&&r==kdr-1;if(!chk)emit(s,src,&mvP,1.);else if(s.st==S0){s.st=SP;emit(s,src,&mvP,1.);}}
       if(!(abs(f-kmf)==1&&r==kmr+1)){St s=s0;double w=1;kmAfter(s,true,false,w);kdAfter(s,true,false);if(s.u){s.u--;emit(s,src,&mvpf,1.);}else emit(s,src,&mvp,1.);}}
     {St s=s0;double w=cM;kmAfter(s,true,false,w);int c=kdAfter(s,true,true);if(c<0)emit(s,src,&mvM,w);else mcls(s,src,&mvM,w,c);}
     {St s=s0;double w=cD;kmAfter(s,true,true,w);kdAfter(s,true,false);emit(s,src,&mvD,w);}
    }
    swapin();}
   // end of file: forget finished items
   if(f==kmf||f==kdf){}
  }
  vector<Poly> out(NST,Poly(ncell,0.));for(auto&e:cur){REAL*o=&out[e.second.first.st][0];const REAL*a=&pool[e.second.second][0];for(int i=0;i<ncell;i++)o[i]+=a[i];}
  return out;}
};
