#pragma once
#include "mv.hpp"
static const u64 CORN=1ull|1ull<<7|1ull<<56|1ull<<63;
static u64 closedC(int k){return (1ull<<k&CORN)?0:NB[k]&CORN;} // closed corner of a king on an edge square next to a corner
static int EFF=0;
struct Node{bool ok=false;int a,b;u64 T,F0,C1,S,dead,cl;int nf;vector<int> ord;vector<u64> W;};
static bool findRegion(u64 R0,int n,u64&C1,L3::Sys&S){u64 R=R0;for(int it=0;it<12;it++){u64 cov=0;if(L3::build(R,{4,4,n},S,&cov)){C1=R;return true;}if(!cov)return false;if(cov==R){C1=R;return true;}R=cov;}return false;}
// T = reserved squares; nf = number of free men (upper bound)
static Node evalNode(int a,int b,u64 T,int nf){Node N;N.a=a;N.b=b;N.T=T;N.nf=nf;u64 fix=1ull<<a|1ull<<b|NB[a]|NB[b];N.cl=closedC(a)|closedC(b);N.F0=~fix&~T;u64 K=KN[a]|KN[b];L3::Sys S;if(T&fix)return N;if(!findRegion(N.F0&~K,nf,N.C1,S))return N;
 N.W=starts(S);if(N.W.empty())return N;{vector<int> o;bool g=false;mt19937 rg(3);for(int m=0;m<12&&!g;m++){o.clear();L3::budget=60;g=L3::park(S,o,nf,m,rg);}if(!g&&EFF){L3::TIE=12;L3::Sys S2;if(L3::build(N.C1,{4,4,nf},S2)){for(int m=0;m<40&&!g;m++){o.clear();L3::budget=100;g=L3::park(S2,o,nf,m,rg);}if(g)N.W=starts(S2);}L3::TIE=0;if(N.W.empty())g=false;}if(!g)return N;}
 u64 cl=N.C1,rest=N.F0&~N.C1;bool ch=true;while(ch){ch=false;for(int s=0;s<64;s++)if(rest>>s&1){bool all=true;for(int k=1;k<=5&&all;k++){Tree t;tree(s,min(k,4),cl,k==4?KN[b]:k==5?KN[a]:0,N.C1,t);bool g=false;for(int e=0;e<64&&!g;e++)if((N.C1>>e&1)&&t.d[e]<999&&room(N.C1,t.p[e],e,N.W,nf-1))g=true;all=g;}if(all){cl|=1ull<<s;rest&=~(1ull<<s);N.ord.push_back(s);ch=true;}}}
 N.dead=rest;N.S=N.F0&~N.C1&~rest;N.ok=true;return N;}
static map<array<u64,3>,Node> NC;
static int openNb(int a,int b){return PC(NB[a]&~closedC(a))+PC(NB[b]&~closedC(b));}
static const Node& node(int a,int b,u64 T){array<u64,3> k{(u64)a,(u64)b,T};auto it=NC.find(k);if(it!=NC.end())return it->second;if(NC.size()>20000)NC.clear();return NC[k]=evalNode(a,b,T,24-openNb(a,b));}
static u64 common(const Node&P,const Node&Q,vector<u64>&w){w.clear();for(u64 x:P.W)for(u64 y:Q.W)if(x==y)w.push_back(x);return w.size();}
// exchange at neighbour square c of king k (other king o), node N
static bool attackPair(const Node&N,int o,int k,int c,int zk,bool zown,int yk,int t,u64 line,bool shieldK){u64 F=(N.C1|N.S)&~(t>=0?1ull<<t:0);int m=N.nf-1-(t>=0);Tree Z,Y;u64 nsz=zk==4?(zown?KN[o]:KN[k]):0,nsy=yk==4?KN[o]:0;tree(c,zk,F,nsz,N.C1,Z);
 vector<pair<int,int>> ze;for(int e=0;e<64;e++)if((N.C1>>e&1)&&Z.d[e]<999)ze.push_back({Z.d[e],e});sort(ze.begin(),ze.end());int tz=0;
 for(auto&p:ze){if(++tz>14)break;int e=p.second;tree(c,yk,F&~(1ull<<e),nsy,N.C1,Y);vector<pair<int,int>> ye;for(int f=0;f<64;f++)if((N.C1>>f&1)&&!(Z.p[e]>>f&1)&&Y.d[f]<999)ye.push_back({Y.d[f],f});sort(ye.begin(),ye.end());int ty=0;for(auto&q:ye){if(++ty>8)break;int f=q.second;
   // men other than y, z, shield keep off both paths, the line and the shield square; z on c then e, y on f
   u64 Q=Z.p[e]|Y.p[f]|line|1ull<<e|1ull<<f|(t>=0?1ull<<t:0);for(u64 w:N.W){int in=(w>>e&1)+(w>>f&1)+(t>=0&&(w>>t&1));if(in)continue;if(room(N.C1,Q,-1,{w},m))return true;}}}
 return false;}
static string whyx;
static bool exch(const Node&N,int k,int o,int c){int dx=c%8-k%8,dy=c/8-k/8;vector<int> Ln;bool clean=true;for(int x=c%8+dx,y=c/8+dy;x>=0&&x<8&&y>=0&&y<8;x+=dx,y+=dy){int s=y*8+x;if(!((N.C1|N.S)>>s&1)){clean=false;break;}Ln.push_back(s);}
 bool diag=dx&&dy;u64 all=0;for(int s:Ln)all|=1ull<<s;
 for(int z=0;z<6;z++){int zk=z<4?z+1:(z==4?4:(diag?2:3));bool own=z<4;for(int yk=1;yk<=4;yk++){bool ok=false;if(clean&&attackPair(N,o,k,c,zk,own,yk,-1,all,false))ok=true;u64 line=0;for(size_t i=0;i<Ln.size()&&!ok;i++){int t=Ln[i];line|=1ull<<t;if(KN[o]>>t&1)continue;
     // the shield man may be a bishop of the colour of t, Q, R or N. if t is not in C1 it walks there from C1 with c still occupied
     bool pl=true;if(!(N.C1>>t&1))for(int sk=1;sk<=4&&pl;sk++){Tree T;tree(t,sk,N.C1|N.S,sk==4?KN[o]:0,N.C1,T);bool g=false;for(int e=0;e<64&&!g;e++)if((N.C1>>e&1)&&T.d[e]<999&&room(N.C1,T.p[e],e,N.W,N.nf-1))g=true;pl=g;}
     if(pl&&attackPair(N,o,k,c,zk,own,yk,t,line,true))ok=true;}
   if(!ok){whyx=string("king ")+nm(k)+" c "+nm(c)+" z "+to_string(z)+" y "+to_string(yk);return false;}}}
 return true;}
static bool allExch(const Node&N){if(!N.ok||N.dead)return false;for(int i=0;i<2;i++){int k=i?N.b:N.a,o=i?N.a:N.b;for(int c=0;c<64;c++)if((NB[k]&~closedC(k))>>c&1)if(!exch(N,k,o,c))return false;}return true;}
typedef array<int,2> Dom;
static u64 dm(Dom d){return 1ull<<d[0]|1ull<<d[1];}
static vector<Dom> allDom(){vector<Dom> v;for(int s=0;s<64;s++){if(s%8<7)v.push_back({s,s+1});if(s<56)v.push_back({s,s+8});}return v;}
// rook of one side walks from domino d to domino n, the other domino x stays
static bool domChange(int a,int b,Dom d,Dom n,Dom x){if(d==n)return true;if((dm(n)&dm(x))||(dm(d)&dm(n)))return false;const Node P=node(a,b,dm(d)|dm(x)),&Q=node(a,b,dm(n)|dm(x));if(!P.ok||!Q.ok)return false;vector<u64> w;if(!common(P,Q,w))return false;u64 F=P.C1|P.S|dm(d);if(dm(n)&~F)return false;Tree T;for(int s:d){tree(s,2,F,0,P.C1,T);bool g=false;for(int e:n)if(T.d[e]<999&&room(P.C1&(Q.C1|Q.S),T.p[e]|dm(n),-1,w,P.nf))g=true;if(!g)return false;}return true;}
// king step a->a2, other king b, reserved T
static u64 needEmpty; // closed corner of a2 that is dead at P: must be known to be empty
static bool kstep(int a,int a2,int b,u64 T,string&why){needEmpty=0;int d=max(abs(a2%8-b%8),abs(a2/8-b/8));if(d<4){why="distance";return false;}const Node P=node(a,b,T);if(!P.ok){why="P";return false;}const Node&Q=node(a2,b,T);if(!Q.ok){why="Q";return false;}
 u64 F=P.C1|P.S;u64 A=NB[a]|1ull<<a,nw=NB[a2]&~A,cl2=closedC(a2)&~A;int fx=2*(a2%8)-a%8,fy=2*(a2/8)-a/8,a3=(fx<0||fx>7||fy<0||fy>7)?-1:fy*8+fx;int lx=2*(a%8)-a2%8,ly=2*(a/8)-a2/8,L=(lx<0||lx>7||ly<0||ly>7)?-1:ly*8+lx;
 needEmpty=cl2&~F;if((needEmpty&~P.dead)||(nw&~F&~cl2)){why="new neighbour not free";return false;} // includes a dead corner
 // (i) knight to a3, further man of every kind to the other new squares
 u64 K=KN[a]|KN[b];Tree t;for(int s=0;s<64;s++)if(nw>>s&1){if(cl2>>s&1)continue;for(int k=1;k<=4;k++){if(s==a3&&k!=4)continue;u64 Fr=F;if(s!=a3&&a3>=0)Fr&=~(1ull<<a3);tree(s,k,Fr|1ull<<s,k==4?KN[b]:0,P.C1,t);bool g=false;for(int e=0;e<64&&!g;e++)if((P.C1>>e&1)&&!(nw>>e&1)&&t.d[e]<999&&room(P.C1,t.p[e]|nw,e,P.W,P.nf-1))g=true;if(!g){why="fill "+nm(s)+" kind "+to_string(k);return false;}}}
 // (ii) N1 leaves a2 (only if a2 is not the closed corner of a, which is empty) and (iii) common window, all other free men in both regions, off the new squares and off knight squares of a2
 vector<u64> w;if(!common(P,Q,w)){why="no common window";return false;}int others=P.nf-PC(nw&~cl2);u64 both=P.C1&Q.C1&~nw;bool g=false;
 if(closedC(a)>>a2&1){if(room(both,0,-1,w,others))g=true;}
 else for(int e=0;e<64&&!g;e++)if((KN[a2]&F&(Q.C1|Q.S)&~nw&~KN[b])>>e&1)if(room(both,1ull<<e,-1,w,others))g=true;
 if(!g){why="landing/room";return false;}
 // (iv) if a is not a closed corner of a2: queen from L, or (L = closed corner of a) queen from the region of Q to a, with a still empty
 if(!(closedC(a2)>>a&1)&&(L<0||(closedC(a)>>L&1))){if(L<0){why="L";return false;}u64 FQ=(Q.C1|Q.S)&~(1ull<<L);tree(a,1,FQ,0,Q.C1,t);bool h=false;for(int e=0;e<64&&!h;e++)if((Q.C1>>e&1)&&t.d[e]<999&&room(Q.C1,t.p[e],e,Q.W,Q.nf))h=true;if(!h){why="queen to a";return false;}}
 return true;}
