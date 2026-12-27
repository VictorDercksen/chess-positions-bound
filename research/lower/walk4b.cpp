// Walk in normal form (REPORT 6.2, phase E).  E lines: continuation steps a->a2 (other king b) with their tempo dominoes; N lines: nodes where all neighbour squares (except closed corners) of king a / of king b are exchangeable.
#include "exch3.hpp"
static vector<pair<int,int>> doms;
static vector<TT> randT(int a,int b,int a2,int n,mt19937&rng){u64 bl=nbr(a)|nbr(b)|1ull<<a|1ull<<b|nbr(a2)|1ull<<a2;vector<pair<int,int>> d;for(auto&p:doms)if(!(bl>>p.first&1)&&!(bl>>p.second&1)){int m=9;for(int k:{a,b,a2})m=min(m,min(cheb(k,p.first),cheb(k,p.second)));if(m>=2)d.push_back(p);}
  auto sc=[&](pair<int,int>p){int n=0;for(int s:{p.first,p.second})for(int k=0;k<8;k++){int X=s%8+DX8[k],Y=s/8+DY8[k];if(((X|Y)&~7)||(bl>>(Y*8+X)&1))n++;}return n;};
  vector<pair<int,TT>> v;for(size_t i=0;i<d.size();i++)for(size_t j=0;j<d.size();j++)if(i!=j){u64 A=1ull<<d[i].first|1ull<<d[i].second,B=1ull<<d[j].first|1ull<<d[j].second;if(A&B)continue;v.push_back({-(sc(d[i])+sc(d[j]))*8+(int)(rng()%40),TT{d[i].first,d[i].second,d[j].first,d[j].second}});}
  sort(v.begin(),v.end());vector<TT> r;for(size_t i=0;i<v.size()&&(int)i<n;i++)r.push_back(v[i].second);return r;}
static int why[8];static bool cont(int a,int a2,int b,const TT&t,const WNode&P,const WNode&Q){u64 T=tm_(t),A=nbr(a)|1ull<<a,A2=nbr(a2)|1ull<<a2,B=nbr(b)|1ull<<b;if(A2&B)return false;u64 fp=P.N.C1|P.N.S,nw=A2&~A;/* the new neighbour squares can be entered: the one ahead by a knight, the other one by every kind */
  {int hx=2*(a2%8)-a%8,hy=2*(a2/8)-a/8,h=((hx|hy)&~7)?-1:hy*8+hx;for(int c=0;c<64;c++)if((nw&~fp)>>c&1){if(c!=h||(T>>c&1)||!canExit(c,3,~fp,fp&~kni(b),P.N.C1)){/* an own knight may use the knight squares of a */why[0]++;return false;}}}
  int lx=2*(a%8)-a2%8,ly=2*(a/8)-a2/8;int L=((lx|ly)&~7)?-1:ly*8+lx;
  // The empty square a: if the square L behind it is a neighbour of a that is not a closed corner, it holds an own queen or rook (normal form), which slides to a.
  // If L is a closed corner (a = b1), a queen enters (the tempo man is a rook) from the region.
  if(!isSealed(a2,a)&&(L<0||isSealed(a,L))){bool g=false;for(int ky=0;ky<1;ky++)g=g||(shieldModes(a2,b,a,Q.N,Q.men,0,ky,true,L)&1);if(!g){why[1]++;return false;}}
  for(int e=0;e<64;e++)if((kni(a2)&~(A|A2|B|T|kni(b))&fp&(Q.N.C1|Q.N.S))>>e&1)for(auto&w:WN)if(!(w.mask&~(P.N.C1&Q.N.C1))&&!(w.mask&(A2|1ull<<e)))if(pc(fp&(Q.N.C1|Q.N.S)&~(w.mask|A2|1ull<<e))+5>=P.men-pc(nw))return true;
  why[5]++;return false;}
int main(int argc,char**argv){int tries=argc>1?atoi(argv[1]):40;load("gc6b.txt");mt19937 rng(11);for(int s=0;s<64;s++){if(s%8<7)doms.push_back({s,s+1});if(s<56)doms.push_back({s,s+8});}FILE*f=fopen(argc>2?"steps4b.txt":"steps4.txt","w");int ne=0,fe=0;
 for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(edge(a)&&edge(b)&&cheb(a,b)>=4){bool can=true;for(int g=0;g<8;g++)if(make_pair(symm(a,g),symm(b,g))<make_pair(a,b))can=false;if(!can)continue;
   bool nA=false,nB=false;auto norm=[&](const TT&t,const WNode&P){if(P.stuck)return;if(!nA&&allEx(a,b,P)){nA=true;fprintf(f,"A %d %d %d %d %d %d\n",a,b,t[0],t[1],t[2],t[3]);}if(!nB&&allEx(b,a,P)){nB=true;fprintf(f,"B %d %d %d %d %d %d\n",a,b,t[0],t[1],t[2],t[3]);}};
   for(int d=0;d<8;d+=2){int X=a%8+DX8[d],Y=a/8+DY8[d];if((X|Y)&~7)continue;int a2=Y*8+X;if(!edge(a2)||cheb(a2,b)<4)continue;if(argc>2&&!(a==2&&a2==1))continue;bool ok=false;for(auto&t:randT(a,b,a2,tries,rng)){WNode P=wnode(a,b,t);if(!P.ok)continue;if(!nA||!nB)norm(t,P);WNode Q=wnode(a2,b,t);if(!Q.ok)continue;if(cont(a,a2,b,t,P,Q)){ok=true;fprintf(f,"E %d %d %d %d %d %d %d\n",a,a2,b,t[0],t[1],t[2],t[3]);break;}}
     if(ok)ne++;else{fe++;printf("no step %c%d->%c%d (%c%d) why %d|%d %d %d %d|%d\n",'a'+a%8,a/8+1,'a'+a2%8,a2/8+1,'a'+b%8,b/8+1,why[0],why[1],why[2],why[3],why[4],why[5]);}memset(why,0,sizeof why);RCN.clear();}
   if(argc<3&&(!nA||!nB)){for(auto&t:randT(a,b,a,tries,rng)){WNode P=wnode(a,b,t);if(P.ok)norm(t,P);if(nA&&nB)break;}RCN.clear();}
   printf("node %c%d %c%d  exchange %d %d\n",'a'+a%8,a/8+1,'a'+b%8,b/8+1,nA,nB);fflush(stdout);fflush(f);}
 printf("steps %d, without %d\n",ne,fe);}
