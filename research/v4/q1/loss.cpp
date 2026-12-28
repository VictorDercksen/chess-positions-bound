// Q1: random members of class F; first condition of V2q that fails
#include "goods.hpp"
static u64 X[4];static inline u64 rot(u64 a,int k){return a<<k|a>>(64-k);}static inline u64 rn(){u64 r=rot(X[1]*5,7)*9,t=X[1]<<17;X[2]^=X[0];X[3]^=X[1];X[1]^=X[2];X[0]^=X[3];X[2]^=t;X[3]=rot(X[3],45);return r;}
static map<int,pair<int,bool>> PI; // pair -> (closed state has room, toOwn)
static bool edge(int s){int x=s%8,y=s/8;return x==0||x==7||y==0||y==7;}
int main(int ac,char**av){ini();set<int> cl;{ifstream f("pairs18.txt");int a,b;while(f>>a>>b)cl.insert(canon(a,b));}
 long N=atol(av[1]);mt19937_64 s0(atoi(av[2]));for(auto&x:X)x=s0();double w=64.0*63;for(int i=0;i<26;i++)w*=(62.0-i)/(i+1);w*=pow(8,26)*2/N;
 // [interior kings][..]
 map<string,array<double,3>> T,V;double tot[3]={0,0,0};
 for(long it=0;it<N;it++){int B[64];int K[2]={(int)(rn()&63),(int)(rn()&63)};if(K[0]==K[1])continue;int ch=max(abs(K[0]%8-K[1]%8),abs(K[0]/8-K[1]/8));if(ch<2)continue;for(int&x:B)x=-1;u64 occ=0;int n=0;while(n<26){u64 r=rn();for(int q=0;q<6&&n<26;q++,r>>=9){int s=r&63;if(s==K[0]||s==K[1]||occ>>s&1)continue;occ|=1ull<<s;B[s]=r>>6&7;n++;}}
  u64 G=0;unsigned char nk[64]={};bool bad=false;for(int i=0;i<2&&!bad;i++){for(int e=0;e<8&&!bad;e++){int L=RL_[K[i]][e];for(int j=0;j<L;j++){int q=RAYS[K[i]][e][j];if(q==K[1-i])break;if(occ>>q&1){int m=B[q];if((m>>2)!=i&&((m&3)==0||(m&3)==(e<4?1:2)))bad=true;G|=1ull<<q;nk[q]|=1<<i;break;}}}for(u64 q=KNA[K[i]];q;q&=q-1)if(B[lz(q)]==(i?3:7))bad=true;}if(bad)continue;
  int cn[2][5]={},nw=0;for(int s=0;s<64;s++)if(B[s]>=0){int m=B[s],q=m&3,co=m>>2;nw+=!co;cn[co][q==0?0:q==1?1:q==3?2:3+((s%8+s/8)&1)]++;}if(nw<11||nw>15)continue;for(int i=0;i<2;i++)if(cn[i][0]<1||cn[i][1]<2||cn[i][2]<2||cn[i][3]<1||cn[i][4]<1)bad=true;if(bad||cn[0][3]+cn[1][3]>4||cn[0][4]+cn[1][4]>4)continue;
  int in=!edge(K[0])+!edge(K[1]);tot[in]+=w;int a=K[0],b=K[1],key=a*64+b;auto p=PI.find(key);if(p==PI.end()){St S;bool r=ch>=4&&enc(a,b,S,false);bool o=r&&toOwn(S);p=PI.emplace(key,make_pair(r,o)).first;}
  bool inclass=cl.count(canon(a,b));bool mat=true;for(int i=0;i<2;i++)if(cn[i][2]>6||cn[i][0]+cn[i][1]+cn[i][2]<7)mat=false;
  // conditions evaluated for every pair; '.' order = first that fails
  string f;GS g;g.ok=false;bool roomS=false,start=false;
  if(ch>=4){if(p->second.first)g=goodS(a,b,G,nk);
   {St S;S.K[0]=a;S.K[1]=b;S.F=G;memset(S.col,2,64);memcpy(S.nk,nk,64);S.R=S.U=0;XF=0;start=regrowX(S);roomS=start&&maxmen(S)<=pc(S.R)-8;}}
  bool own=false,win=false;if(g.ok){int fl[2]={},qn[2]={},O_[2]={};for(u64 q=occ&g.Z;q;q&=q-1){int m=B[lz(q)],co=m>>2;if((m&3)!=2){fl[co]++;if((m&3)!=1)qn[co]++;if((m&3)<2)O_[co]++;}}own=true;for(int i=0;i<2;i++)if(fl[i]<g.m[i]+1||qn[i]<g.h[i]||O_[i]<g.o[i]+1)own=false;
   St S;S.K[0]=a;S.K[1]=b;S.F=G;S.R=0;S.U=0;XF=0;regrowX(S);int w1=-1,w2=-1;for(size_t i=0;i<S.w.size()&&w2<0;i++)for(size_t j=i+1;j<S.w.size();j++)if(!(WM[S.w[i]]&WM[S.w[j]])){w1=S.w[i];w2=S.w[j];break;}if(w1<0)w1=S.w[0];for(int w:{w1,w2})if(w>=0){int n=0,wf=0,bf=0,oo=0,bs=0,bd=0,bl=0;for(u64 m=WM[w]&occ;m;m&=m-1){int z=B[lz(m)];n++;if((z&3)==2)(DK>>lz(m)&1?bd:bl)++;if((z&3)!=2)(z<4?wf:bf)++;else bs++;if((z&3)<2)oo++;}if(n<=6&&wf&&bf&&(oo||bs)&&bd<=2&&bl<=2)win=true;}}
  // table 1: order of V2q: class first
  if(ch<4)f="1a kings closer than 4";else if(!inclass)f=p->second.second?"1c stage 2 ok, class not taken (walk)":p->second.first?"1b own neighbours not reachable (stage 2)":"1a2 closed state has no room";else if(!mat)f="2 material (7 QRN, 6 N)";else if(!start)f="3 no region at start";else if(!roomS)f="4 no room at start";else if(!g.ok)f="5 closing fails";else if(!own)f="6 own men at hand";else if(!win)f="7 no window with allowed content";else f="8 member (good placement not tested)";
  T[f][in]+=w;
  // table 2: class ignored
  string h;if(ch<4)h="1 kings closer than 4";else if(!mat)h="2 material";else if(!start)h="3 no region at start";else if(!roomS)h="4 no room at start";else if(!p->second.first)h="5 closed state has no room (closing not tested)";else if(!g.ok)h="6 closing fails";else if(!own)h="7 own men at hand";else if(!win)h="8 window content";else if(!p->second.second)h="9a all start conditions hold, stage 2 fails";else if(!inclass)h="9b all hold, walk or class missing";else h="9c member";
  V[h][in]+=w;}
 printf("F: %.3g = %.3g (edge,edge) %.3g (one inside) %.3g (both inside)\n",tot[0]+tot[1]+tot[2],tot[0],tot[1],tot[2]);
 for(auto*m:{&T,&V}){puts(m==&T?"-- order of V2q, king pair first":"-- king pair class ignored as long as possible");for(auto&t:*m)printf("%-52s %.3g %.3g %.3g  sum %.3g (%.1f%%)\n",t.first.c_str(),t.second[0],t.second[1],t.second[2],t.second[0]+t.second[1]+t.second[2],100*(t.second[0]+t.second[1]+t.second[2])/(tot[0]+tot[1]+tot[2]));}}
