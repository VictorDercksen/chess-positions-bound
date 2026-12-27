// stage B2/C: from "all neighbours closed by unknown neutral men" to own men, and walks of enclosed kings.  Verified for all kinds by floods.
#include "eng.hpp"
static const u64 CORN=0x8100000000000081ull;static u64 XF=0;// extra squares excluded from the region
static bool regrowX(St&S){u64 oldR=S.R,v=0;for(int i=0;i<2;i++)for(int e=0;e<8;e++)for(int j=0;j<RL_[S.K[i]][e];j++){int q=RAYS[S.K[i]][e][j];u64 b=1ull<<q;if(b&(1ull<<S.K[1-i]))break;if(S.F&b)break;v|=b;}
  u64 M=~(S.F|v|XF|1ull<<S.K[0]|1ull<<S.K[1]|KNA[S.K[0]]|KNA[S.K[1]]);vector<Reg> rs;regions(M,rs);int bi=-1,bc=-1;for(size_t i=0;i<rs.size();i++){int cm=0;for(int w:rs[i].w)if(!(WM[w]&~oldR))cm++;if((cm>0||!oldR)&&pc(rs[i].R)>bc)bc=pc(rs[i].R),bi=i;}if(bi<0)return false;
  S.U|=oldR&~rs[bi].R;S.R=rs[bi].R;S.w=rs[bi].w;S.U&=~S.R;return true;}
static u64 shortc(int k){return KA[k]&CORN&~(CORN&(1ull<<k));}// a corner next to a king on the edge
static bool clean(const St&S,u64 allow){return safe(S);}// men that cannot leave yet may stay where they are, hidden from both kings
static bool absK(St&S,int z,int kindmask){// absorb a frozen man of known colour (or unknown) whose kind is one of kindmask (bits Q R B N)
  if(maxmen(S)+1>pc(S.R)-8)return false;St T=S;T.F&=~(1ull<<z);if(!safe(T))return false;St Q=S;Q.F&=~(1ull<<z);Q.U|=1ull<<z;for(int co=0;co<2;co++)if(S.col[z]==2||S.col[z]==co)for(int k=0;k<4;k++)if((kindmask&(S.col[z]==2?(S.nk[z]>>co&1?4:kindsOf(S,z,co)):15))>>k&1){u64 st=stops(Q,k,co)&~S.R;if(!(back(k,S.R,passes(Q),st)>>z&1))return false;}S=T;return true;}
// can an own man of kind k go from the region to t and shuttle there outside the region?  if needed one square p of the region is given up (emptied) first
static bool canexit2(const St&S,int k,int c,int t){if(canexit(S,k,c,t))return true;u64 P=slide(k,t,passes(S))&stops(S,k,c)&S.R&~(1ull<<t);/* the squares between t and p must be outside R, checked again by canexit */u64 xs=XF;for(;P;P&=P-1){int p=lz(P);St T=S;XF=xs|1ull<<p;bool g=regrowX(T)&&maxmen(T)<=pc(T.R)-8;if(g){absorbU(T);g=!(T.U>>p&1)&&safe(T)&&canexit(T,k,c,t);}XF=xs;if(g)return true;}return false;}
static bool exitFlex(St&S,int c,int t,int km=0b1011){if((S.F|S.U)>>t&1)return false;for(int k=0;k<4;k++)if((km>>k&1)&&!canexit2(S,k,c,t))return false;if((km&3)&&att(S,0,t,1-c))return false;if((km&8)&&(KNA[S.K[1-c]]>>t&1))return false;put(S,t,c,true);return regrowX(S)&&safe(S)&&(absorbU(S),true);}
static int dirOf(int k,int s){for(int e=0;e<8;e++)if(RL_[k][e]&&RAYS[k][e][0]==s)return e;return -1;}
// replace the man on s (neighbour of king c) : kinds out / in.  returns the state after it.  U squares can use the open door: door[u] collects the pairs (colour, kind) that get out while s is empty
static map<int,int>*DOOR=0;
static bool exchange(St&S,int c,int s,int outk,int ink,u64){int k=S.K[c],e=dirOf(k,s);if(!safe(S))return false;St best;bool ok=false;
  for(int j=0;j<RL_[k][e];j++){St T=S;int q=-1;if(j==0){/* no shield: fine when the line behind s is known to be empty (safe() decides) */}else{q=RAYS[k][e][j];if(T.F>>q&1)break;if(!exitFlex(T,c,q))continue;}
    if(!absK(T,s,outk))continue;if(!regrowX(T))continue;St D=T;absorbU(T);if(!safe(T))continue;{St V=T;if(exitFlex(V,c,s,ink)&&(q<0||(absK(V,q,0b1011)&&regrowX(V))))T=V;else if(ink==0b1011&&q>=0){// the shield, a queen or rook, steps back to s; a knight comes from the region
      bool g=true;u64 F0=T.F;St Y=T;Y.F&=~(1ull<<q);for(int kk=0;kk<2;kk++)if(!(flood(kk,1ull<<q,passes(Y)&~T.R,stops(T,kk,c)&~T.R)>>s&1))g=false;St X=T;if(!g||att(T,0,s,1-c)||!exitFlex(X,c,s,0b1000)||!absK(X,q,0b1000))continue;(void)F0;T.F&=~(1ull<<q);put(T,s,c,true);if(!safe(T)||!regrowX(T))continue;}else continue;}absorbU(T);if(!safe(T))continue;
    if(DOOR){for(u64 u=S.U;u;u&=u-1){int z=lz(u);if(D.U>>z&1){for(int co=0;co<2;co++)for(int kk=0;kk<4;kk++)if(back(kk,D.R,passes(D),stops(D,kk,co)&~D.R)>>z&1)(*DOOR)[z]|=1<<(co*4+kk);}else (*DOOR)[z]=255;}}
    if(!ok||pc(T.U)<pc(best.U))best=T;ok=true;if(!DOOR&&!T.U)break;}
  if(ok)S=best;return ok;}
static bool enc(int a,int b,St&S,bool own){S.K[0]=a;S.K[1]=b;S.F=0;S.R=0;memset(S.nk,0,64);memset(S.col,2,64);XF=0;u64 sh=shortc(a)|shortc(b);for(int i=0;i<2;i++)for(u64 q=KA[S.K[i]]&~sh;q;q&=q-1){int z=lz(q);if(S.F>>z&1)return false;S.F|=1ull<<z;S.col[z]=own?i:2;S.nk[z]=1<<i;}S.U=0;if(!regrowX(S))return false;S.U=~(S.F|S.R|1ull<<a|1ull<<b);S.H=sh;for(int i=0;i<2;i++)for(u64 q=shortc(S.K[i]);q;q&=q-1)S.nk[lz(q)]=1<<i;if(maxmen(S)>pc(S.R)-8)return false;absorbU(S);return safe(S)&&clean(S,sh);}
static string why;
// exchanges all unknown neighbours in some order; keeps the state.  An own queen, rook or knight already there counts as own, so of the own colour only bishops have to leave.
static bool toOwn(St&S){bool pr=true;while(pr){pr=false;for(int c=0;c<2;c++)for(u64 q=KA[S.K[c]]&S.F;q;q&=q-1){int z=lz(q);if(S.col[z]!=2)continue;St T=S;if(exchange(T,c,z,0b1111,0b1011,0)){S=T;pr=true;}}
    if(S.U){map<int,int> d;DOOR=&d;for(int c=0;c<2;c++)for(u64 q=KA[S.K[c]]&S.F;q;q&=q-1){int z=lz(q);St T=S;exchange(T,c,z,S.col[z]==2?0b1111:0b1011,0b1011,0);}DOOR=0;for(auto&x:d)if(((kindsOf(S,x.first,0)|kindsOf(S,x.first,1)<<4)&~x.second)==0&&(S.U>>x.first&1)){S.U&=~(1ull<<x.first);pr=true;}if(pr){regrowX(S);absorbU(S);}}}
  for(int c=0;c<2;c++)for(u64 q=KA[S.K[c]]&S.F;q;q&=q-1)if(S.col[lz(q)]==2){why="exchange "+nm(lz(q))+"\n"+show(S);return false;}return true;}
static map<int,pair<bool,St>> ENC;
static bool encOwn(int a,int b,St&S){auto it=ENC.find(a*64+b);if(it==ENC.end()){St T;bool ok=enc(a,b,T,false)&&toOwn(T);it=ENC.emplace(a*64+b,make_pair(ok,T)).first;}S=it->second.second;return it->second.first;}
static bool step(int a,int b,int c,int t){// king c goes to t
  St S;if(!encOwn(a,b,S)){why="enc";return false;}int k=S.K[c],o=S.K[1-c];u64 al=shortc(a)|shortc(b);if(!(KA[k]>>t&1)||max(abs(t%8-o%8),abs(t/8-o/8))<4)return false;bool tc=shortc(k)>>t&1;
  if(tc&&((S.F|S.U|S.R)>>t&1)){why="corner";return false;}if(!tc&&!exchange(S,c,t,0b1011,0b1000,al)){why="knight to "+nm(t)+"\n"+show(S);return false;}
  vector<int> T;for(u64 q=KA[t]&~KA[k]&~(1ull<<k)&~shortc(t);q;q&=q-1)T.push_back(lz(q));sort(T.begin(),T.end());bool ok=false;St B;do{St W=S;bool g=true;for(int z:T)if(!exitFlex(W,c,z)){g=false;break;}if(g&&clean(W,al)){B=W;ok=true;break;}}while(next_permutation(T.begin(),T.end()));if(!ok){why="new neighbours "+show(S);return false;}S=B;
  if(!tc&&!absK(S,t,0b1000)){why="knight leaves"+show(S);return false;}XF=KNA[t]|1ull<<t;if(!regrowX(S)){why="regrow";XF=0;return false;}absorbU(S);if(!clean(S,al)||pc(S.R)-8<maxmen(S)){why="clear knight squares "+show(S);XF=0;return false;}
  // the king moves
  S.K[c]=t;S.H=0;for(int i=0;i<2;i++)for(u64 q=shortc(S.K[i])&S.U;q;q&=q-1)if(S.nk[lz(q)]>>i&1)S.H|=1ull<<lz(q);if(!safe(S)||(S.F&KNA[t]&~KA[k])){}if(!safe(S)){why="king step "+show(S);XF=0;return false;}XF=0;for(u64 q=S.F&KNA[t];q;q&=q-1)if(S.col[lz(q)]!=c){why="knight square";return false;}
  if(!regrowX(S)){why="regrow2";return false;}absorbU(S);u64 al2=shortc(S.K[0])|shortc(S.K[1])|al;if(!(shortc(t)>>k&1)){if(!exitFlex(S,c,k)&&!exitFlex(S,c,k,0b1000)){why="fill behind "+show(S);return false;}}
  for(u64 q=KA[k]&S.F&~KA[t];q;q&=q-1)if(!absK(S,lz(q),0b1011)){why="old neighbours "+nm(lz(q))+show(S);return false;}if(!regrowX(S))return false;absorbU(S);if(!safe(S)){why="not safe "+show(S);return false;}St Z;return true;}
static int symm(int s,int g){int x=s%8,y=s/8;if(g&1)x=7-x;if(g&2)y=7-y;if(g&4)swap(x,y);return y*8+x;}
static int canon(int a,int b){int best=1<<20;for(int g=0;g<8;g++)for(int s=0;s<2;s++){int p=symm(a,g),q=symm(b,g);if(s)swap(p,q);best=min(best,p*64+q);}return best;}
static map<int,int> LU;
int main(int c,char**v){ini();int md=atoi(v[1]);map<int,int> ownok;map<int,string> bad;set<int> cls;map<int,vector<int>> rev;map<string,int> W;
  for(int a=0;a<64;a++)for(int b=0;b<64;b++){int ds=max(abs(a%8-b%8),abs(a/8-b/8));if(ds>=md&&canon(a,b)==a*64+b)cls.insert(a*64+b);}
  long st=0;for(int p:cls){int a=p/64,b=p%64;why="";St S0;bool o=encOwn(a,b,S0);if(!o&&why=="")why="enclosed state men "+to_string(maxmen(S0))+" R "+to_string(pc(S0.R))+"\n"+show(S0);if(o&&S0.U)LU[p]=pc(S0.U);ownok[p]=o;if(!o)bad[p]=why;for(int k=0;k<2;k++)for(u64 q=KA[k?b:a];q;q&=q-1){int t=lz(q);why="";if(step(a,b,k,t)){st++;rev[k?canon(a,t):canon(t,b)].push_back(p);}else if(why!=""){W[why.substr(0,12)]++;if(c>4&&(a%8==0||a/8==0||a%8==7||a/8==7)&&(b%8==0||b/8==0||b%8==7||b/8==7)&&(t%8==0||t/8==0||t%8==7||t/8==7))printf("STEP %s%s king %d to %s: %s\n",nm(a).c_str(),nm(b).c_str(),k,nm(t).c_str(),why.c_str());}}}
  int T=canon(0,56);set<int> R={T};vector<int> q={T};for(size_t i=0;i<q.size();i++)for(int p:rev[q[i]])if(R.insert(p).second)q.push_back(p);
  auto in=[&](int s){return s%8>0&&s%8<7&&s/8>0&&s/8<7;};int n[3][4]={};for(int p:cls){int t=in(p/64)+in(p%64);n[t][0]++;n[t][1]+=ownok[p];n[t][2]+=R.count(p);n[t][3]+=ownok[p]&&R.count(p);}
  for(int t=0;t<3;t++)printf("interior %d: classes %d, own men %d, walk to a1a8 %d, both %d\n",t,n[t][0],n[t][1],n[t][2],n[t][3]);printf("steps %ld, classes with locked squares left %zu\n",st,LU.size());for(auto&w:W)printf("  %s: %d\n",w.first.c_str(),w.second);
  if(c>2)for(int p:cls)if(in(p/64)+in(p%64)<=atoi(v[2]))printf("%s%s own %d walk %d\n",nm(p/64).c_str(),nm(p%64).c_str(),ownok[p],(int)R.count(p));
  ofstream f("pairs_ok.txt");for(int p:cls)if(ownok[p]&&R.count(p))f<<p/64<<" "<<p%64<<"\n";int sh=0;for(auto&b:bad)if(!in(b.first/64)&&!in(b.first%64))if(sh++<atoi(v[3]))printf("%s%s %s\n",nm(b.first/64).c_str(),nm(b.first%64).c_str(),b.second.c_str());}
