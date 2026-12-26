#pragma once
#include "geo.hpp"
// per king: rays with their squares; limits
struct Ray{int d;vector<int> sq;int L=1;};
struct King{int k;vector<Ray> r;u64 nb,z;};
static King mkKing(int k){King K;K.k=k;K.nb=nbr(k);K.z=kni(k);int x=k%8,y=k/8;for(int d=0;d<8;d++){Ray R;R.d=d;int X=x,Y=y;while(1){X+=DX8[d];Y+=DY8[d];if((X|Y)&~7)break;R.sq.push_back(Y*8+X);}if(R.sq.size())K.r.push_back(R);}return K;}
static u64 limited(const King&K){u64 m=0;for(auto&r:K.r)for(int i=0;i<r.L;i++)m|=1ull<<r.sq[i];return m;}
// exit test: man of kind kd (0Q 1R 2B 3N) on t, blocked squares occ (t itself ignored), may stop on St, target T
static bool canExit(int t,int kd,u64 occ,u64 St,u64 T){u64 seen=1ull<<t;int st[64],n=0;st[n++]=t;occ&=~(1ull<<t);while(n){int s=st[--n];int x=s&7,y=s>>3;
    if(kd==3){for(int d=0;d<8;d++){int X=x+KX8[d],Y=y+KY8[d];if((X|Y)&~7)continue;u64 b=1ull<<(Y*8+X);if((occ&b)||(seen&b)||!(St&b))continue;if(T&b)return true;seen|=b;st[n++]=Y*8+X;}}
    else for(int d=(kd==2);d<8;d+=kd?2:1){int X=x,Y=y;while(1){X+=DX8[d];Y+=DY8[d];if((X|Y)&~7)break;u64 b=1ull<<(Y*8+X);if(occ&b)break;if((seen&b)||!(St&b))continue;if(T&b)return true;seen|=b;st[n++]=Y*8+X;}}}
  return false;}
static bool sealed(const King&K,const Ray&r){ // open ray of length 1 whose square touches only the capsule
  return r.sq.size()==1&&!(nbr(r.sq[0])&~(K.nb|1ull<<K.k));}
// can the unknown men on X be brought to C0 one after the other?
static bool clearSet(u64 X,u64 occStatic,u64 passEmpty,u64 C0,u64 noStop,vector<int>*ord){u64 ex=0,rest=X;u64 all=~0ull;if(ord)ord->clear();
  while(rest){bool ch=false;u64 q=rest;while(q){int t=__builtin_ctzll(q);q&=q-1;u64 fr=C0|ex|passEmpty;bool ok=true;for(int k=0;k<4&&ok;k++)if(!canExit(t,k,all&~fr,(C0|ex)&~noStop,C0))ok=false;if(ok){rest&=~(1ull<<t);ex|=1ull<<t;ch=true;if(ord)ord->push_back(t);}}if(!ch)return false;}
  return true;}
// Fill all unfilled rays of K by own men from C0.
//  st: state per ray: 0 filled, j>=2 shield at distance j (squares 1..j-1 empty), 8 open
//  stat: squares that never move in this stage (kings, other box, gadget squares...)
// Result: X = squares whose unknown men are brought to C0 first; order of the filled rays; u = number of fillings;
// u1 of them work only for the kinds in acc1 (bits Q1 R2 N8), the others for each of Q, R, N.
struct Fill{bool ok=false;u64 X=0;vector<int> order;int u=0,u1=0,acc1=11;};
static bool fillWith(const King&K,const vector<int>&st,u64 stat,u64 C0,u64 noStopAll,u64 noStopN,u64 X,Fill&f){
  u64 E=0,far=0,filled=0;for(size_t i=0;i<K.r.size();i++){auto&r=K.r[i];int s=st[i];if(s==0)filled|=1ull<<r.sq[0];else if(s==8){for(int q:r.sq)E|=1ull<<q;}else{for(int j=0;j<s-1;j++)E|=1ull<<r.sq[j];far|=1ull<<r.sq[s-1];}}
  if(X&(E|far|filled|stat|C0))return false;
  if(!clearSet(X,0,E,C0,noStopAll|E,nullptr))return false;
  int un[8],nu=0;for(size_t i=0;i<K.r.size();i++)if(st[i]){if(st[i]==8&&sealed(K,K.r[i]))continue;un[nu++]=i;}
  u64 fr=C0|X|E;f.order.clear();f.u=nu;f.u1=0;f.acc1=11;bool done[8]={0};int cnt=0;
  while(cnt<nu){int bi=-1,bk=0;for(int u=0;u<nu;u++)if(!done[u]){int n=K.r[un[u]].sq[0],kk=0;for(int k:{0,1,3})if(canExit(n,k,~fr,k==3?fr&~noStopN:fr,C0))kk|=1<<k;if(__builtin_popcount(kk)>__builtin_popcount(bk)){bk=kk;bi=u;}}
    if(bi<0)return false;if(bk!=11){f.u1++;f.acc1&=bk;if(!f.acc1)return false;}done[bi]=true;cnt++;fr&=~(1ull<<K.r[un[bi]].sq[0]);f.order.push_back(un[bi]);}
  return true;}
template<class V>static Fill fill(const King&K,const vector<int>&st,u64 stat,u64 C0,u64 noStopAll,u64 noStopN,int maxX,V value){Fill best;double bv=0;auto tryX=[&](u64 X){Fill f;if(pc(X)>maxX||!fillWith(K,st,stat,C0,noStopAll,noStopN,X,f))return false;f.X=X;f.ok=true;double v=value(f);if(v>bv){bv=v;best=f;}return true;};
  tryX(0);if(best.ok&&best.u1==0)return best;
  u64 E=0,bl=stat|C0|1ull<<K.k;for(size_t i=0;i<K.r.size();i++){auto&r=K.r[i];int s=st[i];if(s==0)bl|=1ull<<r.sq[0];else if(s==8){for(int q:r.sq)bl|=1ull<<q,E|=1ull<<q;}else for(int j=0;j<s;j++){bl|=1ull<<r.sq[j];if(j<s-1)E|=1ull<<r.sq[j];}}
  u64 cand=~bl;vector<int> c;for(int s=0;s<64;s++)if(cand>>s&1&&cheb(s,K.k)<=4)c.push_back(s);sort(c.begin(),c.end(),[&](int a,int b){return make_pair(cheb(a,K.k),a)<make_pair(cheb(b,K.k),b);});
  bool one=false;for(int a:c)if(tryX(1ull<<a)&&best.u1==0)return best;
  // everything that can be cleared, then drop squares from far to near as long as the result does not get worse
  u64 ex=0,rest=0;for(int s:c)rest|=1ull<<s;bool ch=true;while(ch){ch=false;u64 q=rest;while(q){int t=__builtin_ctzll(q);q&=q-1;u64 fr=C0|ex|E;bool ok=true;for(int k=0;k<4&&ok;k++)if(!canExit(t,k,~fr,(C0|ex)&~(noStopAll|E),C0))ok=false;if(ok){rest&=~(1ull<<t);ex|=1ull<<t;ch=true;}}}
  u64 X=ex;Fill f0;if(!fillWith(K,st,stat,C0,noStopAll,noStopN,X,f0))return best;for(size_t i=c.size();i-->0;)if(X>>c[i]&1){Fill f;if(fillWith(K,st,stat,C0,noStopAll,noStopN,X&~(1ull<<c[i]),f)&&f.u1<=f0.u1){X&=~(1ull<<c[i]);f0=f;}}
  tryX(X);return best;}
