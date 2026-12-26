#pragma once
#include "phase.hpp"
typedef array<int,4> TT;// tempo dominoes: u,v for the men of king a's colour, u2,v2 for the men of king b's colour
static u64 tm_(const TT&t){return 1ull<<t[0]|1ull<<t[1]|1ull<<t[2]|1ull<<t[3];}
static bool isSealed(int k,int c){return !(nbr(c)&~(nbr(k)|1ull<<k));}
struct Node{bool ok=false;u64 C1=0,S=0;vector<pair<int,int>> flag;vector<int> ord,sord;};// flag: (slot,kind) that cannot leave
static unordered_map<u64,RLres> RCN;
static Node nodeEval(int a,int b,u64 G,int gmen){ // G reserved squares, gmen men on them
  Node N;u64 caps=nbr(a)|nbr(b)|1ull<<a|1ull<<b;if(G&caps&~(nbr(a)|nbr(b)))return N;u64 U=~(caps|kni(a)|kni(b)|G);int se=0;for(int s=0;s<64;s++)if((nbr(a)>>s&1&&isSealed(a,s))||(nbr(b)>>s&1&&isSealed(b,s)))se++;
  int nf=28-pc(caps)-gmen+se;auto it=RCN.find(U);if(it==RCN.end())it=RCN.emplace(U,RL(U,nf,false)).first;RLres&r=it->second;if(!r.ok||r.amax<nf)return N;N.C1=r.R;N.ord=r.ord;N.S=~(caps|G|N.C1);
  // all men on S can be brought into C1 one after the other, in a fixed order, whatever they are
  u64 rest=N.S,cl=0,ns=kni(a)|kni(b);bool ch=true;while(rest&&ch){ch=false;u64 q=rest;while(q){int x=__builtin_ctzll(q);q&=q-1;u64 F=N.C1|cl;bool good=true;for(int k=0;k<4&&good;k++)if(k<3?!canExit(x,k,~F,F,N.C1):!(canExit(x,3,~F,F&~kni(a),N.C1)&&canExit(x,3,~F,F&~kni(b),N.C1)))good=false;if(good){rest&=~(1ull<<x);cl|=1ull<<x;ch=true;N.sord.push_back(x);}}}
  {u64 q=rest;while(q){int x=__builtin_ctzll(q);q&=q-1;u64 F=N.C1|cl;for(int k=0;k<4;k++)if(k<3?!canExit(x,k,~F,F,N.C1):!(canExit(x,3,~F,F&~kni(a),N.C1)&&canExit(x,3,~F,F&~kni(b),N.C1)))N.flag.push_back({x,k});}}
  // room: after leaving an empty window there must be place for all men
  if(pc(N.C1|N.S)-12-4<nf)return N;N.ok=true;return N;}
// can the man on capsule square c of king k (other king o) be exchanged, for the kinds in mask km?
static bool exch(int k,int o,int c,u64 G,const Node&N,int km=15){int dx=c%8-k%8,dy=c/8-k/8;vector<int> cand;bool clean=true;int X=c%8,Y=c/8;while(1){X+=dx;Y+=dy;if((X|Y)&~7)break;int s=Y*8+X;if(s==o)break;if((N.C1|N.S)>>s&1){cand.push_back(s);continue;}clean=false;break;}
  for(int kd=0;kd<4;kd++)if(km>>kd&1){bool ok=false;u64 F=N.C1|N.S,ns=kd==3?kni(k)|kni(o):0;/* slots can be emptied first; a knight never stops next-to-king knight squares */if(clean)ok=canExit(c,kd,~F,F&~ns,N.C1);for(size_t i=0;i<cand.size()&&!ok;i++){u64 fr=F&~(1ull<<cand[i]);ok=canExit(c,kd,~fr,fr&~ns,N.C1&~(1ull<<cand[i]));}if(!ok)return false;}
  return true;}
static bool allExch(int a,int b,u64 G,const Node&N,int skipA=-1,int skipB=-1){for(int c=0;c<64;c++){if(nbr(a)>>c&1&&c!=skipA&&!isSealed(a,c)&&!exch(a,b,c,G,N))return false;if(nbr(b)>>c&1&&c!=skipB&&!isSealed(b,c)&&!exch(b,a,c,G,N))return false;}return true;}
