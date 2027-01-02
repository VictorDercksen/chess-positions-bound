// 6-men tables, king and two men against king and two men. 2 bits per position: 1 loss, 2 draw, 3 win for the side to move.
// A class is a pair of piece pairs (A,B) with A<=B, A belonging to colour 0; other colourings by flipping.
// Colour 0's king is kept on files a-c by the left-right mirror.
#pragma once
#include "tb5m.hpp"
struct TB6{struct Cl{int a,b;size_t n;};vector<Cl> cl;int pid[5][5],cid[15][15],ps[15],pk[15][2];uint16_t pi[15][25][25];vector<array<uint8_t,2>> pl[15];vector<const uint8_t*> v;
 static int ms(int s){return s+4-2*(s%5);}
 TB6(){int n=0;for(int a=0;a<5;a++)for(int b=a;b<5;b++){pid[a][b]=pid[b][a]=n;pk[n][0]=a;pk[n][1]=b;memset(pi[n],255,sizeof pi[n]);auto ok=[](int k,int s){return k!=P||(s>=5&&s<20);};
   for(int s=0;s<25;s++)for(int t=0;t<25;t++){if(s==t||!ok(a,s)||!ok(b,t)||(a==b&&s>t))continue;pi[n][s][t]=pl[n].size();if(a==b)pi[n][t][s]=pl[n].size();pl[n].push_back({(uint8_t)s,(uint8_t)t});}ps[n]=pl[n].size();n++;}
  for(int a=0;a<15;a++)for(int b=a;b<15;b++)cl.push_back({a,b,750ull*ps[a]*ps[b]});auto np=[&](const Cl&c){return (pk[c.a][0]==0)+(pk[c.a][1]==0)+(pk[c.b][0]==0)+(pk[c.b][1]==0);};stable_sort(cl.begin(),cl.end(),[&](auto&x,auto&y){return np(x)<np(y);});
  for(size_t i=0;i<cl.size();i++)cid[cl[i].a][cl[i].b]=i;v.resize(cl.size());}
 static string fn(int c){return "t6/"+to_string(c);}
 bool mapf(size_t c){if(v[c])return true;int f=open(fn(c).c_str(),O_RDONLY);if(f<0)return false;void*p=mmap(0,(cl[c].n+3)/4,PROT_READ,MAP_SHARED,f,0);close(f);if(p==MAP_FAILED)return false;madvise(p,(cl[c].n+3)/4,MADV_RANDOM);v[c]=(const uint8_t*)p;return true;}
 static bool is(const Pos&x){return __builtin_popcount(x.o[0])==3&&__builtin_popcount(x.o[1])==3;}
 int pr(const Pos&x,int c,int&s,int&t)const{int k[2],q[2],n=0;for(int i=0;i<5;i++)for(B32 b=x.p[c][i];b;b&=b-1){k[n]=i;q[n++]=__builtin_ctz(b);}s=q[0];t=q[1];return pid[k[0]][k[1]];}
 size_t ix(int c,int t,int K0,int K1,int ia,int ib)const{return (((t*15ull+K0/5*3+K0%5)*25+K1)*ps[cl[c].a]+ia)*ps[cl[c].b]+ib;}
 // class and index of a 3-against-3 position
 void loc(const Pos&x0,int&c,size_t&i)const{int s,t,u,w;int a=pr(x0,0,s,t),b=pr(x0,1,u,w);if(a>b){loc(flip(x0),c,i);return;}int K0=__builtin_ctz(x0.p[0][K]),K1=__builtin_ctz(x0.p[1][K]);if(K0%5>2){K0=ms(K0);K1=ms(K1);s=ms(s);t=ms(t);u=ms(u);w=ms(w);}c=cid[a][b];i=ix(c,x0.t,K0,K1,pi[a][s][t],pi[b][u][w]);}
 int get(const Pos&x)const{int c;size_t i;loc(x,c,i);return v[c][i>>2]>>(2*(i&3))&3;}
};
