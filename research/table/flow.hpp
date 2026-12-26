// Timeless relaxation of the proof kernel: per-file word automata coupled by pawn flows across file edges.
#pragma once
#include <bits/stdc++.h>
using namespace std;
// word: 1-prefixed binary, bottom pawn = most significant after the prefix; bit 1 = white, 0 = black.
struct Cost{ int8_t xw,cb,xb,cw; }; // white pawns captured as pawns, captures by black, black pawns captured, captures by white
inline bool leq(const Cost&a,const Cost&b){return a.xw<=b.xw&&a.cb<=b.cb&&a.xb<=b.xb&&a.cw<=b.cw;}
inline bool addMin(vector<Cost>&v,const Cost&c){for(auto&x:v)if(leq(x,c))return false; v.erase(remove_if(v.begin(),v.end(),[&](const Cost&x){return leq(c,x);}),v.end()); v.push_back(c); return true;}
struct Local{
 int M; vector<vector<Cost>> t; // [word][aw][dw][ab][db]
 int key(int w,int aw,int dw,int ab,int db)const{int m=M+1;return (((w*m+aw)*m+dw)*m+ab)*m+db;}
 const vector<Cost>&get(int w,int aw,int dw,int ab,int db)const{return t[key(w,aw,dw,ab,db)];}
 static string toS(int w){string s;while(w>1){s+=(w&1)?'W':'B';w>>=1;}reverse(s.begin(),s.end());return s;}
 static int toI(const string&s){int w=1;for(char c:s)w=2*w+(c=='W');return w;}
 Local(int M_):M(M_),t(128*(size_t)pow(M_+1,4)){
  struct St{int w,aw,dw,ab,db;Cost c;}; deque<St> q;
  auto push=[&](int w,int aw,int dw,int ab,int db,Cost c){ if(aw>M||dw>M||ab>M||db>M||c.cb>M||c.cw>M)return; if(addMin(t[key(w,aw,dw,ab,db)],c))q.push_back({w,aw,dw,ab,db,c});};
  push(toI("WB"),0,0,0,0,{0,0,0,0});
  while(!q.empty()){ St s=q.front();q.pop_front(); bool live=false; for(auto&x:t[key(s.w,s.aw,s.dw,s.ab,s.db)])if(!memcmp(&x,&s.c,4))live=true; if(!live)continue;
   string u=toS(s.w);int n=u.size();
   for(int i=0;i<n;i++){ string r=u;r.erase(i,1);int ri=toI(r); bool W=u[i]=='W'; Cost c=s.c;
     bool free=true; if(W){for(int j=i+1;j<n;j++)if(u[j]=='B')free=false;}else for(int j=0;j<i;j++)if(u[j]=='W')free=false;
     if(free)push(ri,s.aw,s.dw,s.ab,s.db,c);                        // promotion
     if(W){push(ri,s.aw,s.dw+1,s.ab,s.db,c); Cost d=c;d.xw++;d.cb++;push(ri,s.aw,s.dw,s.ab,s.db,d); string v=u;v[i]='B';push(toI(v),s.aw,s.dw,s.ab+1,s.db,d);}
     else {push(ri,s.aw,s.dw,s.ab,s.db+1,c); Cost d=c;d.xb++;d.cw++;push(ri,s.aw,s.dw,s.ab,s.db,d); string v=u;v[i]='W';push(toI(v),s.aw+1,s.dw,s.ab,s.db,d);}
   }
   {Cost d=s.c;d.cw++;push(s.w,s.aw+1,s.dw,s.ab,s.db,d);d=s.c;d.cb++;push(s.w,s.aw,s.dw,s.ab+1,s.db,d);} // capture on the last rank with immediate promotion (also when 6 pawns stand on the file)
   if(n<6)for(int i=0;i<=n;i++){string v=u;v.insert(i,1,'W');Cost d=s.c;d.cw++;push(toI(v),s.aw+1,s.dw,s.ab,s.db,d); v=u;v.insert(i,1,'B');d=s.c;d.cb++;push(toI(v),s.aw,s.dw,s.ab+1,s.db,d);}
  }}
};
// Is there an assignment of flows within resources R (xw<=R.xw, ...), with every flow count <= F per edge direction?
struct Flow{ const Local&L; Flow(const Local&l):L(l){}
 bool feasible(const int*word,Cost R,int F)const{
  map<array<int8_t,4>,vector<Cost>> cur,nx; cur[{0,0,0,0}]={{0,0,0,0}}; int M=L.M;
  for(int f=0;f<8;f++){ nx.clear();
   for(auto&[e,cs]:cur){ int Fw=f==7?0:min<int>(F,R.cw),Fb=f==7?0:min<int>(F,R.cb);
    for(int wr=0;wr<=Fw;wr++)for(int wl=0;wl+wr<=Fw;wl++)for(int br=0;br<=Fb;br++)for(int bl=0;bl+br<=Fb;bl++){
     int aw=e[0]+wl,dw=e[1]+wr,ab=e[2]+bl,db=e[3]+br; if(aw>M||dw>M||ab>M||db>M)continue;
     auto&lv=L.get(word[f],aw,dw,ab,db); if(lv.empty())continue;
     vector<Cost>*tgt=nullptr;
     for(auto&c:cs)for(auto&l:lv){Cost d{(int8_t)(c.xw+l.xw),(int8_t)(c.cb+l.cb),(int8_t)(c.xb+l.xb),(int8_t)(c.cw+l.cw)}; if(!leq(d,R))continue; if(!tgt)tgt=&nx[{(int8_t)wr,(int8_t)wl,(int8_t)br,(int8_t)bl}]; addMin(*tgt,d);}
    }}
   swap(cur,nx); if(cur.empty())return false;}
  return true;}
};
