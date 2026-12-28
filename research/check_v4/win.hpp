// own code of the referee. Window cell i = 3*l+s, l=0..3 (long), s=0..2. Types 0..7: wO wD wL wN bO bD bL bN.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <map>
#include <set>
#include <string>
#include <algorithm>
#include <array>
#include <functional>
using namespace std; typedef uint32_t u32; typedef uint64_t u64; typedef uint16_t u16;
enum{wO,wD,wL,wN,bO,bD,bL,bN};
static const char*TN[8]={"wO","wD","wL","wN","bO","bD","bL","bN"};
inline int col(int i){return (i/3+i%3)&1;} // 0 dark for c0=0
const int DARK=0b101010101010101010101010; // unused
struct Cont{ int n[8]; int size()const{int s=0;for(int i=0;i<8;i++)s+=n[i];return s;} };
inline u32 pk(const Cont&c){u32 r=0;for(int i=0;i<8;i++)r|=(u32)c.n[i]<<(4*i);return r;}
inline Cont upk(u32 v){Cont c;for(int i=0;i<8;i++)c.n[i]=(v>>(4*i))&15;return c;}
inline int sz(u32 v){int s=0;for(int i=0;i<8;i++)s+=(v>>(4*i))&15;return s;}
inline bool subq(u32 a,u32 b){for(int i=0;i<8;i++)if(((a>>(4*i))&15)>((b>>(4*i))&15))return false;return true;} // a subset b
inline bool validpair(int w,int b){ // w in 0..3, b in 4..7
  if(w==wN&&b==bN)return false; if(w==wD&&b==bD)return false; if(w==wL&&b==bL)return false; return true;}
inline bool haspair(u32 v){for(int w=0;w<4;w++)if((v>>(4*w))&15)for(int b=4;b<8;b++)if((v>>(4*b))&15)if(validpair(w,b))return true;return false;}
struct Conts{ vector<u32> v; map<u32,int> id; vector<char> valid;
  Conts(){ Cont c; function<void(int,int)> rec=[&](int t,int left){ if(t==8){ if(c.n[wD]+c.n[bD]>3||c.n[wL]+c.n[bL]>3)return; u32 k=pk(c); if(!haspair(k))return; id[k]=v.size(); v.push_back(k); return;}
     for(int k=0;k<=left;k++){c.n[t]=k;rec(t+1,left-k);} c.n[t]=0;}; rec(0,6);} };
