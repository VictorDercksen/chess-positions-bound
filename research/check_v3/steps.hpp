// referee: steps between nodes
#pragma once
#include "e.hpp"
// clean node: every man that is no neighbour of a king stands on R; the squares of locks are empty
static bool node(int a,int b,int P,int pc,S&s){if(!nodeState(a,b,P,pc,s))return false;s.U=0;return true;}
static bool fillAll(T&t,int c,vector<int> q,long&bud){if(q.empty())return true;if(--bud<0)return false;for(size_t i=0;i<q.size();i++){T u=t;if(!putNb(u,c,q[i]))continue;vector<int> r=q;r.erase(r.begin()+i);if(fillAll(u,c,r,bud)){t=u;return true;}}return false;}
static vector<int> leftover;
static bool absAll(T&t,vector<int> q){leftover.clear();while(!q.empty()){bool g=false;for(size_t i=0;i<q.size();i++)if(absorbH(t,q[i])){q.erase(q.begin()+i);g=true;break;}if(!g){leftover=q;return false;}}return true;}
static int PERM3=0;static u64 IGN=0;/* locked men that are still there */
static bool sameNode(const S&s,const S&e){if((s.F&~IGN)!=e.F||(s.U&~e.U)||s.K[0]!=e.K[0]||s.K[1]!=e.K[1]||s.P!=e.P)return false;FOR(q,s.F&~IGN)for(int c=0;c<2;c++)if(s.m[q][c]&~e.m[q][c])return false;
 // no reserve man (type 8 or 3) may stay behind, except Q, R on a square at a knight's distance of the other king
 FOR(q,s.F){int g=s.tag[q];if(g==8||g==99||(g==3&&!PERM3&&!((NA[s.K[0]]|NA[s.K[1]])>>q&1)))return false;}return (s.R&~IGN)==(e.R&~IGN);}
static const char*W="";
// make sure that no man at a knight's distance of sq t (outside R) can be a hostile knight; c = colour of the king that goes to t
static bool clearKn(T&t,int c,int to){FOR(q,NA[to]&t.s.F){if(!(t.s.m[q][1-c]>>3&1))continue;if(!(KG[t.s.K[1-c]]>>q&1))return false;if(!exch(t,1-c,q,3)&&!exch(t,1-c,q,7))return false;}return true;}
static int onlyV=-1;
static bool kingStep1(const S&s0,int c,int to,T&out,const vector<int>&pre,int pk){leftover.clear();int k=s0.K[c],o=s0.K[1-c];if(!(KG[k]>>to&1)||cheb(to,o)<3||to==s0.P){W="geom";return false;}if(s0.pc!=c&&(pawnAtt(s0.P,s0.pc)>>to&1)){W="pawn guards";return false;}
 S e;if(!node(c?s0.K[0]:to,c?to:s0.K[1],s0.P,s0.pc,e)){W="end node";return false;}
 vector<int> nn=lst(KG[to]&~KG[k]&~BB(k)&~CO&~s0.pw()),od=lst(KG[k]&~KG[to]&~BB(to)&~CO&~s0.pw());
 // variants: 0 knight on to; 1 man on to stays unknown own; order of knight-square clearing
 for(int v=0;v<4;v++){if(onlyV>=0&&v!=onlyV)continue;T t;t.s=s0;t.a.clr();t.a.see(t.s);bool corner=CO>>to&1;if(corner&&v)break;
  {bool g=true;for(int q:pre)if(g&&!exchH(t,c,q,pk))g=false;if(!g){W="pre-exchange";continue;}}
  if(v>=2){if(!clearKn(t,c,to)){W="knight pre";continue;}}
  if(!corner&&!(v&1)){if(!exchH(t,c,to,8)){W="knight to t";continue;}}
  long bud=300;if(!fillAll(t,c,nn,bud)){W="new neighbours";continue;}
  if(v<2&&!clearKn(t,c,to)){W="hostile knight";continue;}
  if(!corner){if(!absorb(t,to)){W="leave t";continue;}}
  S&s=t.s;if(s.U>>to&1){W="t unknown";continue;}
  S m=s;m.K[c]=to;u64 x=(vis(m)|NA[to]|BB(to));if(x&s.U&~BB(k)){W="unknown squares";continue;}if(!shrink(s,x)){W="room";continue;}m=s;m.K[c]=to;if(!safe(m)){// ends of the lines
    bool g=false;for(int i=0;i<2&&!g;i++)for(int d=0;d<8&&!g;d++)for(int j=0;j<RN[m.K[i]][d];j++){int q=RY[m.K[i]][d][j];if(!(m.blk()>>q&1))continue;if(m.F>>q&1){int bad=0;for(int kk=0;kk<4;kk++)if((m.m[q][1-i]>>kk&1)&&la(d,kk))bad=1;if(bad){for(int km:{8,d<4?4:2}){T f=t;if(exch(f,1-i,q,km)){S z=f.s;if(!shrink(z,x))continue;S y=z;y.K[c]=to;if(safe(y)){f.s=z;t=f;m=y;g=true;break;}}}}}break;}if(!g){W="king step";continue;}}
  t.s=m;if(!fin(t)){W="after step";continue;}t.a.see(t.s);
  vector<int> od2=od;bool okk=true;
  if(!(CO>>k&1)){if(!putNb(t,c,k)){// take an old neighbour away first
     okk=false;for(size_t i=0;i<od.size()&&!okk;i++){T f=t;if(absorb(f,od[i])&&putNb(f,c,k)){t=f;od2.erase(od2.begin()+i);okk=true;}}}}
  if(!okk){W="fill k";continue;}
  if(!absAll(t,od2)){W="old neighbours";continue;}
  restore(t);S e2=e;if(!sameNode(t.s,e2)){W="end differs";if(getenv("DBG"))fprintf(stderr,"%s\n%s\n",pic(t.s).c_str(),pic(e2).c_str());continue;}out=t;return true;}
 return false;}
static bool kingStep(const S&s0,int c,int to,T&out){vector<int> none;if(kingStep1(s0,c,to,out,none,0))return true;vector<int> l=leftover;if(l.empty())return false;for(int pk:{11,8,4,3}){vector<int> p=l;for(int r=0;r<3;r++){if(kingStep1(s0,c,to,out,p,pk))return true;if(leftover.empty())break;bool nw=false;for(int q:leftover)if(!count(p.begin(),p.end(),q)){p.push_back(q);nw=true;}if(!nw)break;}}W="old neighbours";return false;}
static bool pawnBack(const S&s0,T&out){int x=s0.P,y=s0.pc?x+8:x-8;if(y<8||y>55)return false;if(y==s0.K[0]||y==s0.K[1]){W="king in the way";return false;}if(pawnAtt(y,s0.pc)>>s0.K[1-s0.pc]&1){W="gives check";return false;}
 S e;if(!node(s0.K[0],s0.K[1],y,s0.pc,e)){W="end node";return false;}
 T t;t.s=s0;t.a.clr();t.a.see(t.s);if(t.s.F>>y&1){bool g=absorbH(t,y);if(!g){
    W="y neighbour";return false;}}
 for(int rep=0;rep<3;rep++){S&s=t.s;if(s.U>>y&1){W="y unknown";return false;}S m=s;m.P=y;u64 v=(vis(m)|BB(y))&~BB(x);if(v&s.U){W="unknown behind x";return false;}if(!shrink(s,v)){W="room";return false;}m=s;m.P=y;if(safe(m)){t.s=m;break;}if(rep==2){W="unsafe";return false;}
  bool g=false;for(int i=0;i<2&&!g;i++)for(int d=0;d<8&&!g;d++)for(int j=0;j<RN[m.K[i]][d];j++){int q=RY[m.K[i]][d][j];if(!(m.blk()>>q&1))continue;if(m.F>>q&1){int bad=0;for(int kk=0;kk<4;kk++)if((m.m[q][1-i]>>kk&1)&&la(d,kk))bad=1;if(bad)for(int km:{8,d<4?4:2}){T f=t;if(exch(f,1-i,q,km)){t=f;g=true;break;}}}break;}if(!g){W="line end";return false;}}
 if(!fin(t)){W="after step";return false;}t.a.see(t.s);
 for(int i=0;i<2;i++)if((KG[t.s.K[i]]>>x&1)){if(!putNb(t,i,x)){W="fill x";return false;}}
 restore(t);if(!sameNode(t.s,e)){W="end differs";if(getenv("DBG"))fprintf(stderr,"%s\n%s\n",pic(t.s).c_str(),pic(e).c_str());return false;}out=t;return true;}
