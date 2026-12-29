// Boxes of boards: every square has a 13-bit set of allowed contents.
// code 0 empty; 1..6 white P N B R Q K; 7..12 black. Checks hold for EVERY board in the box.
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef uint16_t M; typedef unsigned long long ull;
static const int DX[8]={1,0,-1,0,1,1,-1,-1},DY[8]={0,1,0,-1,1,-1,1,-1}; // 0-3 rook, 4-7 bishop
static const int NX[8]={1,2,-1,-2,1,2,-1,-2},NY[8]={2,1,2,1,-2,-1,-2,-1};
static int RY[64][8][8],NT[64][8],KT[64][8]; // -1 ends
static void tab(){for(int s=0;s<64;s++)for(int d=0;d<8;d++){int x=s%8,y=s/8;int n=0;for(int k=1;k<8;k++){int a=x+k*DX[d],b=y+k*DY[d];if(a<0||a>7||b<0||b>7)break;RY[s][d][n++]=8*b+a;}RY[s][d][n]=-1;KT[s][d]=RY[s][d][0];int a=x+NX[d],b=y+NY[d];NT[s][d]=(a<0||a>7||b<0||b>7)?-1:8*b+a;}}
enum{P=1,N,B,R,Q,K};
static inline M bit(int c,int k){return 1<<(k+6*c);} static inline M all(int c){return 0x3f<<(1+6*c);}
static const M E0=1;
struct Bx{M m[64];int8_t k[2];}; // k: king squares (fixed); turn is implicit
static inline M line(int c,int d){return d<4?bit(c,R)|bit(c,Q):bit(c,B)|bit(c,Q);}
static inline int pat(int t,int c,int i){int x=t%8+(i?1:-1),y=t/8+(c?1:-1);return x<0||x>7||y<0||y>7?-1:8*y+x;} // squares from which a pawn of c attacks t
#define SUB(a,b) (((a)&~(b))==0)
// square t is attacked by c on every board; returns hint (0..7 ray, 8 knight.. ) and attacker/path
struct Hit{int a;int n;int path[7];};
static bool defAtt(const Bx&b,int c,int t,vector<Hit>*out=0){bool f=false;
 for(int i=0;i<8;i++){int s=NT[t][i];if(s>=0&&SUB(b.m[s],bit(c,N))){f=true;if(out)out->push_back({s,0,{}});else return true;}}
 for(int i=0;i<2;i++){int s=pat(t,c,i);if(s>=0&&SUB(b.m[s],bit(c,P))){f=true;if(out)out->push_back({s,0,{}});else return true;}}
 for(int i=0;i<8;i++){int s=KT[t][i];if(s>=0&&b.m[s]==bit(c,K)){f=true;if(out)out->push_back({s,0,{}});else return true;}}
 for(int d=0;d<8;d++){M L=line(c,d);Hit h;h.n=0;for(int*r=RY[t][d];*r>=0;r++){if(!SUB(b.m[*r],L|E0))break;if(!(b.m[*r]&E0)){h.a=*r;f=true;if(out)out->push_back(h);else return true;break;}h.path[h.n++]=*r;}}
 return f;}
static bool defSafe(const Bx&b,int c,int t){ // t is not attacked by c on any board
 for(int i=0;i<8;i++){int s=NT[t][i];if(s>=0&&(b.m[s]&bit(c,N)))return false;s=KT[t][i];if(s>=0&&(b.m[s]&bit(c,K)))return false;}
 for(int i=0;i<2;i++){int s=pat(t,c,i);if(s>=0&&(b.m[s]&bit(c,P)))return false;}
 for(int d=0;d<8;d++)for(int*r=RY[t][d];*r>=0;r++){if(b.m[*r]&line(c,d))return false;if(!(b.m[*r]&E0))break;}
 return true;}
struct Tr;typedef shared_ptr<Tr> T; struct Mv{int s,d,p;}; // p promotion kind
struct Tr{Mv w;vector<pair<Mv,T>> r;Bx at;}; // at: the box where the move is played // winner's move, answers to the possible replies
static ull cnt,capn;
static T win(const Bx&b,int c,int k); 
// loser l is to move and in check on every board: every possible reply loses
static bool lost(const Bx&b,int l,int k,vector<pair<Mv,T>>*r){int c=l^1,t=b.k[l];vector<Hit>h;if(++cnt>capn||!defAtt(b,c,t,&h))return false;
 vector<pair<Mv,Bx>> need;
 for(int i=0;i<8;i++){int d=KT[t][i];if(d<0)continue;if(SUB(b.m[d],all(l)))continue;Bx x=b;x.m[t]=E0;x.m[d]=bit(l,K);x.k[l]=d;if(!defAtt(x,c,d))need.push_back({{t,d,0},x});}
 // squares that stop every hit: attacker or path of the shortest line
 size_t best=0;for(size_t i=1;i<h.size();i++)if(h[i].n<h[best].n)best=i;
 vector<int>D(h[best].path,h[best].path+h[best].n);D.push_back(h[best].a);
 auto add=[&](int s,int d,int kd,int pr,int*path,int n){Bx x=b;for(int i=0;i<n;i++)x.m[path[i]]=E0;x.m[s]=E0;x.m[d]=bit(l,pr?pr:kd);if(!defAtt(x,c,t))need.push_back({{s,d,pr},x});};
 for(int d:D){bool cap=b.m[d]&all(c); // a square of the line can also hold another attacker
  for(int i=0;i<8;i++){int s=NT[d][i];if(s>=0&&(b.m[s]&bit(l,N)))add(s,d,N,0,0,0);}
  for(int e=0;e<8;e++){int pth[7],n=0;for(int*q=RY[d][e];*q>=0;q++){for(int kd:{B,R,Q})if((b.m[*q]&bit(l,kd))&&(line(l,e)&bit(l,kd)))add(*q,d,kd,0,pth,n);if(!(b.m[*q]&E0))break;pth[n++]=*q;}}
  int up=l?-8:8;bool last=d/8==(l?0:7);auto pw=[&](int s,int*pp,int n){if(last)for(int pr:{Q,R,B,N})add(s,d,P,pr,pp,n);else add(s,d,P,0,pp,n);};
  if(cap){for(int i=0;i<2;i++){int s=pat(d,l,i);if(s>=0&&(b.m[s]&bit(l,P)))pw(s,0,0);}}
  if(b.m[d]&E0){int s=d-up;if(s>=0&&s<64){if(b.m[s]&bit(l,P))pw(s,0,0);if(d/8==(l?4:3)&&(b.m[s]&E0)&&(b.m[s-up]&bit(l,P)))pw(s-up,&s,1);}}
 }
 if(need.empty())return true; if(k<=0)return false; if(need.size()>40)return false;
 for(auto&q:need){T w=win(q.second,c,k);if(!w)return false;if(r)r->push_back({q.first,w});}
 return true;}
static bool tryMove(const Bx&b,int c,Mv m,int k,Tr&o){ o.at=b; // assumes geometry and path were tested
 Bx x=b;M mv=b.m[m.s];x.m[m.s]=E0;x.m[m.d]=m.p?bit(c,m.p):mv;if(b.k[c]>=0&&m.s==b.k[c])x.k[c]=m.d;
 if(!defAtt(x,c,x.k[c^1]))return false; if(x.k[c]>=0&&!defSafe(x,c^1,x.k[c]))return false;
 o.w=m;o.r.clear();return lost(x,c^1,k-1,&o.r);}
// c to move forces mate in <= k moves, all checks, on every board
static T win(const Bx&b,int c,int k){ if(++cnt>capn)return 0;
 for(int j=1;j<=k;j++){Tr o;M own=all(c);auto okd=[&](int d){return !(b.m[d]&(own|bit(c^1,K)));};
 for(int s=0;s<64;s++){M m=b.m[s];if(!m||!SUB(m,own))continue;
  if(m==bit(c,N)){for(int i=0;i<8;i++){int d=NT[s][i];if(d>=0&&okd(d)&&tryMove(b,c,{s,d,0},j,o))return make_shared<Tr>(o);}}
  else if(m==bit(c,K)){if(b.k[c]<0)continue;for(int i=0;i<8;i++){int d=KT[s][i];if(d>=0&&okd(d)&&tryMove(b,c,{s,d,0},j,o))return make_shared<Tr>(o);}}
  else if(m==bit(c,P)){int up=c?-8:8,d=s+up;bool last=d/8==(c?0:7);auto go=[&](int d)->bool{if(last){for(int p:{Q,N,R,B})if(tryMove(b,c,{s,d,p},j,o))return true;return false;}return tryMove(b,c,{s,d,0},j,o);};
   if(b.m[d]==E0&&go(d))return make_shared<Tr>(o);for(int i=0;i<2;i++){int x=s%8+(i?1:-1);if(x<0||x>7)continue;int e=s/8*8+x+up;if(!(b.m[e]&E0)&&okd(e)&&go(e))return make_shared<Tr>(o);}}
  else for(int d=0;d<8;d++)if(SUB(m,line(c,d)))for(int*q=RY[s][d];*q>=0;q++){if(okd(*q)&&tryMove(b,c,{s,*q,0},j,o))return make_shared<Tr>(o);if(b.m[*q]!=E0)break;}
 }if(cnt>capn)return 0;}
 return 0;}
static bool fenBox(const string&f,Bx&b,int&turn){istringstream i(f);string x,t;i>>x>>t;for(auto&m:b.m)m=E0;int r=7,a=0;for(char h:x){if(h=='/'){r--;a=0;}else if(isdigit(h))a+=h-'0';else{int k=string(" PNBRQKpnbrqk").find(h);b.m[8*r+a]=1<<k;if(k==6)b.k[0]=8*r+a;if(k==12)b.k[1]=8*r+a;a++;}}turn=t=="b";return true;}
