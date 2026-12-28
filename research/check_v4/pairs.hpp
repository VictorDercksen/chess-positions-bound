// enumeration of window types and linked pairs from the board (own code)
#pragma once
#include "win.hpp"
struct WT{int mw,mb,c0; bool operator<(const WT&o)const{return tie(mw,mb,c0)<tie(o.mw,o.mb,o.c0);} };
struct LP{int p,sp,q,sq; bool operator<(const LP&o)const{return tie(p,sp,q,sq)<tie(o.p,o.sp,o.q,o.sq);} }; // sp: end row of p that is left (0: l=0, 1: l=3), sq: end row of q that is new
struct Win{int sq[12];int kind;}; // squares by cell
struct Board{ vector<Win> W; struct L{int a,b,sa,sb;}; vector<L> links;
  Board(){ for(int o=0;o<2;o++)for(int r=0;r<8;r++)for(int f=0;f<8;f++){int H=o?3:4,Wd=o?4:3; if(r+H>8||f+Wd>8)continue; Win w; w.kind=o; for(int l=0;l<4;l++)for(int s=0;s<3;s++)w.sq[3*l+s]=o?(r+s)*8+f+l:(r+l)*8+f+s; W.push_back(w);} 
    for(int a=0;a<(int)W.size();a++)for(int b=0;b<(int)W.size();b++)if(a!=b){ u64 A=0,B=0;for(int i=0;i<12;i++)A|=1ull<<W[a].sq[i],B|=1ull<<W[b].sq[i]; if(__builtin_popcountll(A&B)!=9)continue; 
      auto side=[&](int x,u64 O){u64 e0=0,e1=0;for(int s=0;s<3;s++)e0|=1ull<<W[x].sq[s],e1|=1ull<<W[x].sq[9+s]; u64 X=0;for(int i=0;i<12;i++)X|=1ull<<W[x].sq[i]; X&=~O; if(X==e0)return 0; if(X==e1)return 1; fprintf(stderr,"strip not an end row\n");exit(1);};
      links.push_back({a,b,side(a,B),side(b,A)});} } };
inline u64 kn(int k){u64 r=0;for(int d=0;d<64;d++){int a=abs(d/8-k/8),b=abs(d%8-k%8);if(a*b==2)r|=1ull<<d;}return r;}
inline u64 nb(int k){u64 r=0;for(int d=0;d<64;d++){int a=abs(d/8-k/8),b=abs(d%8-k%8);if(max(a,b)<=1)r|=1ull<<d;}return r;}
inline int dist(int a,int b){return max(abs(a/8-b/8),abs(a%8-b%8));}
struct Types{ map<WT,int> id; vector<WT> t; int get(WT w){auto it=id.find(w);if(it!=id.end())return it->second;int k=t.size();id[w]=k;t.push_back(w);return k;} };
inline bool admis(int mw,int mb){ if(__builtin_popcount(mw)>1||__builtin_popcount(mb)>1)return false; const int A=(1<<3)|(1<<6),B=(1<<5)|(1<<8); if(((mw&A)&&(mb&B))||((mw&B)&&(mb&A)))return false; return true;}
// bit3: with bit1, only windows that are admissible under the full masks
// mode bit0: include steps (t excluded with its neighbours); bit1: partial masks (old + any subset of new); bit2: during a step the neighbours of t are NOT excluded
inline void enumtypes(Types&T,set<LP>&P,int mode){ Board B; int nw=B.W.size();
  vector<u64> WS(nw);for(int i=0;i<nw;i++)for(int j=0;j<12;j++)WS[i]|=1ull<<B.W[i].sq[j];
  set<pair<u64,pair<u64,u64>>> seen;
  auto run=[&](u64 MW,u64 MB,u64 forb,u64 FW=0,u64 FB=0){ FW|=MW;FB|=MB; if(!(mode&8)&&!seen.insert({MW,{MB,forb}}).second)return; vector<int> ty(nw,-1); for(int i=0;i<nw;i++){ if(WS[i]&forb)continue; int a=0,b=0;for(int j=0;j<12;j++){if(MW>>B.W[i].sq[j]&1)a|=1<<j;if(MB>>B.W[i].sq[j]&1)b|=1<<j;} if(!admis(a,b))continue; if(mode&8){int fa=0,fc=0;for(int j=0;j<12;j++){if(FW>>B.W[i].sq[j]&1)fa|=1<<j;if(FB>>B.W[i].sq[j]&1)fc|=1<<j;} if(!admis(fa,fc))continue;} int s=B.W[i].sq[0]; ty[i]=T.get({a,b,(s/8+s%8)&1}); }
    for(auto&l:B.links)if(ty[l.a]>=0&&ty[l.b]>=0)P.insert({ty[l.a],l.sa,ty[l.b],l.sb}); };
  for(int kw=0;kw<64;kw++)for(int kb=0;kb<64;kb++)if(dist(kw,kb)>=2){ run(kn(kb),kn(kw),nb(kw)|nb(kb));
    if(mode&1)for(int c=0;c<2;c++)for(int t=0;t<64;t++){int k=c?kb:kw,o=c?kw:kb; if(dist(k,t)!=1||dist(t,o)<2)continue; u64 fb=nb(kw)|nb(kb); if(!(mode&4))fb|=nb(t); 
      u64 nw_=kn(t)&~kn(k); vector<u64> subs; if(mode&2){u64 s=nw_;while(1){subs.push_back(s);if(!s)break;s=(s-1)&nw_;}} else subs.push_back(nw_);
      for(u64 s:subs){ if(c==0)run(kn(kb),kn(kw)|s,fb,0,kn(t)); else run(kn(kb)|s,kn(kw),fb,kn(t),0);} } } }
