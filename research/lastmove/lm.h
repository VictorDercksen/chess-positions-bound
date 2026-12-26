// last-move library. Squares s=8*r+f. Pieces: char, upper=white. '.' empty.
#pragma once
#include <bits/stdc++.h>
using namespace std;
struct Pos{char b[64];bool wtm;int cr;int ep;}; // cr bits 1K 2Q 4k 8q ; ep=-1 none, -2 unknown
static const int ND[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
static const int KD[8][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{1,-1},{-1,1},{-1,-1}};
inline bool on(int f,int r){return f>=0&&f<8&&r>=0&&r<8;}
inline bool isW(char c){return c>='A'&&c<='Z';}
inline bool own(char c,bool w){return c!='.'&&isW(c)==w;}
inline char low(char c){return c|32;}
inline char mk(char l,bool w){return w?(char)(l-32):l;}
// checkers of colour w on square k
inline int checkers(const char*b,int k,bool w,int*out){int n=0;int f=k&7,r=k>>3;
 for(auto&d:ND)if(on(f+d[0],r+d[1])&&b[8*(r+d[1])+f+d[0]]==mk('n',w))out[n++]=8*(r+d[1])+f+d[0];
 for(int i=0;i<8;i++){int x=f+KD[i][0],y=r+KD[i][1],s=1;while(on(x,y)){char c=b[8*y+x];if(c!='.'){if(isW(c)==w){char l=low(c);
   if(l=='q'||l==(i<4?'r':'b')||(s==1&&l=='k')||(s==1&&l=='p'&&i>=4&&KD[i][1]==(w?-1:1)))out[n++]=8*y+x;}break;}x+=KD[i][0];y+=KD[i][1];s++;}}
 return n;}
inline int findk(const char*b,bool w){char c=mk('k',w);for(int i=0;i<64;i++)if(b[i]==c)return i;return -1;}
inline bool attacked(const char*b,int k,bool byW){int o[16];return checkers(b,k,byW,o)>0;}
struct Mat{int e[2],p[2],men,f;};
inline Mat mat(const char*b){int n[128]={0},d[128]={0};Mat m{};for(int i=0;i<64;i++)if(b[i]!='.'){m.men++;n[(int)b[i]]++;if(((i&7)+(i>>3))%2==0)d[(int)b[i]]++;}
 for(int w=0;w<2;w++){auto P=[&](char c){return (int)mk(c,w);};auto g=[](int a,int b){return max(a-b,0);};int D=d[P('b')],L=n[P('b')]-D;
  m.p[w]=n[P('p')];m.e[w]=g(n[P('q')],1)+g(n[P('r')],2)+g(n[P('n')],2)+g(D,1)+g(L,1);}
 for(int x=0;x<8;x++){int w=0;for(int y=0;y<8;y++){char c=b[8*y+x];if(c=='P')w++;else if(c=='p'&&w){w--;m.f++;}}}
 return m;}
inline bool boardInv(const char*b){Mat m=mat(b);int a=m.p[1]+m.e[1],q=m.p[0]+m.e[0];return a<=8&&q<=8&&m.men+a+q<=40+m.f;}
inline bool inv(const Pos&p){int k=findk(p.b,!p.wtm);return boardInv(p.b)&&!attacked(p.b,k,p.wtm);}
struct Opt{bool material=true;};
// enumerate predecessors P: mover M = !wtm; the move is pseudo-legal and D's king is not attacked by M in P.
template<class F> bool unmoves(const Pos&q,Opt o,F cb){
 bool M=!q.wtm,D=q.wtm;int kd=findk(q.b,D);int up=M?1:-1;int last=M?7:0,prank=M?1:6;
 auto lockd=[&](int s){return ((q.cr&1)&&(s==4||s==7))||((q.cr&2)&&(s==4||s==0))||((q.cr&4)&&(s==60||s==63))||((q.cr&8)&&(s==60||s==56));};
 auto tryP=[&](Pos&P)->bool{ if(attacked(P.b,kd,M))return false; if(o.material&&!boardInv(P.b))return false; return cb(P);};
 static const char caps[]="pnbrq";
 auto basic=[&](int src,int dst,char mover,bool cap)->bool{
   if(lockd(src)||lockd(dst))return false;
   Pos P=q;P.wtm=M;P.ep=-2;P.b[dst]='.';P.b[src]=mover;
   if(!cap)return tryP(P);
   P.b[dst]=mk('n',D);if(attacked(P.b,kd,M))return false;
   if(!o.material)return cb(P);
   for(int i=0;i<5;i++){char c=caps[i];if(c=='p'&&(dst<8||dst>=56))continue;P.b[dst]=mk(c,D);if(tryP(P))return true;}
   return false;};
 if(q.ep>=0){int home=q.ep-8*up,land=q.ep+8*up;Pos P=q;P.wtm=M;P.ep=-2;
   if(q.b[land]!=mk('p',M)||q.b[home]!='.'||q.b[q.ep]!='.')return false;P.b[land]='.';P.b[home]=mk('p',M);return tryP(P);}
 for(int dst=0;dst<64;dst++){char c=q.b[dst];if(!own(c,M))continue;char l=low(c);int f=dst&7,r=dst>>3;
  auto both=[&](int s,char mv){return basic(s,dst,mv,false)||basic(s,dst,mv,true);};
  if(l=='n'||l=='k'){for(int i=0;i<8;i++){int x=f+(l=='n'?ND[i][0]:KD[i][0]),y=r+(l=='n'?ND[i][1]:KD[i][1]);if(on(x,y)&&q.b[8*y+x]=='.'&&both(8*y+x,c))return true;}
   if(l=='k'&&r==(M?0:7)&&(f==6||f==2)){int h=8*r;int rs=h+(f==6?7:0),rt=h+(f==6?5:3);
     if(q.b[h+4]=='.'&&q.b[rs]=='.'&&q.b[rt]==mk('r',M)&&(f==6||q.b[h+1]=='.')&&!lockd(h+4)){Pos P=q;P.wtm=M;P.ep=-2;P.b[dst]='.';P.b[rt]='.';P.b[h+4]=mk('k',M);P.b[rs]=mk('r',M);
       if(!attacked(P.b,h+4,D)&&!attacked(P.b,rt,D)&&tryP(P))return true;}}}
  if(l=='b'||l=='r'||l=='q')for(int i=(l=='b'?4:0);i<(l=='r'?4:8);i++){int x=f+KD[i][0],y=r+KD[i][1];while(on(x,y)&&q.b[8*y+x]=='.'){if(both(8*y+x,c))return true;x+=KD[i][0];y+=KD[i][1];}}
  if(l=='p'){int y=r-up;if(y!=(M?0:7)){ if(q.b[8*y+f]=='.'&&basic(8*y+f,dst,c,false))return true;
     if(y-up==prank&&q.b[8*y+f]=='.'&&q.b[8*(y-up)+f]=='.'&&basic(8*(y-up)+f,dst,c,false))return true;
     for(int dx=-1;dx<=1;dx+=2)if(on(f+dx,y)&&q.b[8*y+f+dx]=='.'){if(basic(8*y+f+dx,dst,c,true))return true;
       if(r==(M?5:2)&&q.b[8*y+f]=='.'&&q.b[8*(r+up)+f]=='.'){
         Pos P=q;P.wtm=M;P.b[dst]='.';P.b[8*y+f+dx]=c;P.b[8*y+f]=mk('p',D);P.ep=dst;if(tryP(P))return true;}}}}
  if((l=='n'||l=='b'||l=='r'||l=='q')&&r==last){char pw=mk('p',M);int y=r-up;if(q.b[8*y+f]=='.'&&basic(8*y+f,dst,pw,false))return true;
     for(int dx=-1;dx<=1;dx+=2)if(on(f+dx,y)&&q.b[8*y+f+dx]=='.'&&basic(8*y+f+dx,dst,pw,true))return true;}
 }
 return false;}
inline bool hasPred(const Pos&q,Opt o,int depth){ return unmoves(q,o,[&](Pos&P){return depth<=1||hasPred(P,o,depth-1);});}
inline Pos parse(const string&b,const string&t,const string&c,const string&e){Pos p;memset(p.b,'.',64);int y=7,x=0;for(char ch:b){if(ch=='/'){y--;x=0;}else if(isdigit(ch))x+=ch-'0';else p.b[8*y+x++]=ch;}
 p.wtm=t=="w";p.cr=0;for(char ch:c)p.cr|=ch=='K'?1:ch=='Q'?2:ch=='k'?4:ch=='q'?8:0;p.ep=e=="-"?-1:(e[0]-'a')+8*(e[1]-'1');return p;}
