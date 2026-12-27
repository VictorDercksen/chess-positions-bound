// Independent check of a non-losing set for 5x5 chess (Gardner). Shares no code with the search.
// usage: check w|b set.txt tb.bin
// board: array of 25 chars; the set lists positions with side S to move and S's move (from, to, promotion).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <algorithm>
#include <iostream>
#include <fstream>
using namespace std;typedef unsigned __int128 K128;
struct Bd{char a[25];bool white;};
static bool W(char c){return c>='A'&&c<='Z';}static bool E(char c){return c=='.';}static char up(char c){return c>='a'?c-32:c;}
struct M{int f,t;char pr;};
static const int kd[8][2]={{1,0},{1,1},{0,1},{-1,1},{-1,0},{-1,-1},{0,-1},{1,-1}},nd[8][2]={{1,2},{2,1},{2,-1},{1,-2},{-1,-2},{-2,-1},{-2,1},{-1,2}};
static void pseudo(const Bd&b,vector<M>&o){o.clear();for(int s=0;s<25;s++){char c=b.a[s];if(E(c)||W(c)!=b.white)continue;int x=s%5,y=s/5;char u=up(c);
  auto on=[&](int X,int Y){return X>=0&&X<5&&Y>=0&&Y<5;};
  if(u=='P'){int d=b.white?1:-1,Y=y+d;if(!on(x,Y))continue;auto add=[&](int t){if(Y==0||Y==4)for(char p:{'Q','R','B','N'})o.push_back({s,t,p});else o.push_back({s,t,0});};if(E(b.a[5*Y+x]))add(5*Y+x);for(int e:{-1,1})if(on(x+e,Y)){char z=b.a[5*Y+x+e];if(!E(z)&&W(z)!=b.white)add(5*Y+x+e);}}
  else if(u=='N'||u=='K')for(auto&d:(u=='N'?nd:kd)){int X=x+d[0],Y=y+d[1];if(on(X,Y)){char z=b.a[5*Y+X];if(E(z)||W(z)!=b.white)o.push_back({s,5*Y+X,0});}}
  else for(int i=0;i<8;i++){if(u=='R'&&(i&1))continue;if(u=='B'&&!(i&1))continue;for(int k=1;k<5;k++){int X=x+k*kd[i][0],Y=y+k*kd[i][1];if(!on(X,Y))break;char z=b.a[5*Y+X];if(E(z)){o.push_back({s,5*Y+X,0});continue;}if(W(z)!=b.white)o.push_back({s,5*Y+X,0});break;}}}}
static Bd play(const Bd&b,M m){Bd r=b;char c=r.a[m.f];r.a[m.f]='.';r.a[m.t]=m.pr?(b.white?m.pr:(char)(m.pr+32)):c;r.white=!b.white;return r;}
// the king of colour w is attacked: some pseudo-move of the other side takes it
static bool inch(const Bd&b,bool w){Bd c=b;c.white=!w;static thread_local vector<M> o;pseudo(c,o);for(M&m:o)if(b.a[m.t]==(w?'K':'k'))return true;return false;}
static void legal(const Bd&b,vector<M>&r){vector<M> o;pseudo(b,o);r.clear();for(M&m:o)if(!inch(play(b,m),b.white))r.push_back(m);}
static K128 key(const Bd&b){static const char*S=".PNBRQKpnbrqk";K128 k=0,l=0;for(int i=0;i<25;i++){k=k*13+(strchr(S,b.a[i])-S);l=l*13+(strchr(S,b.a[i/5*5+4-i%5])-S);}return min(k,l);}
static int men(const Bd&b){int n=0;for(char c:b.a)n+=c!='.';return n;}
static bool bare(const Bd&b,bool w){int n=0;for(char c:b.a)n+=c!='.'&&W(c)==w;return n==1;}
// tables: file order is by men, then pawns, then type order; index is stm, K, k, men in ascending type and square
static map<string,size_t> off;static vector<unsigned char> T;static vector<string> cfg;
static void layout(){const string ty="PNBRQpnbrq";vector<string> L={""};for(char c:ty)L.push_back(string(1,c));for(int i=0;i<10;i++)for(int j=i;j<10;j++)L.push_back(string(1,ty[i])+ty[j]);auto pw=[](const string&s){int n=0;for(char c:s)n+=up(c)=='P';return n;};stable_sort(L.begin(),L.end(),[&](const string&a,const string&b){return make_pair(a.size(),pw(a))<make_pair(b.size(),pw(b));});size_t o=0;for(auto&s:L){off[s]=o;cfg.push_back(s);size_t n=1250;for(size_t i=0;i<s.size();i++)n*=25;o+=n;}T.resize(o);}
static int tbl(const Bd&b){size_t i=b.white?0:1;for(char k:{'K','k'})for(int s=0;s<25;s++)if(b.a[s]==k)i=i*25+s;string q;for(char c:string("PNBRQpnbrq"))for(int s=0;s<25;s++)if(b.a[s]==c){q+=c;i=i*25+s;}return T[off.at(q)+i];}
static bool SW;
// S does not lose according to the tables (value for the side to move: 1 loss, 2 draw, 3 win)
static bool tsafe(const Bd&b){int v=tbl(b);return b.white==SW?v>=2:(v==1||v==2);}
int main(int c,char**v){SW=v[1][0]=='w';layout();{ifstream f(v[3],ios::binary);f.read((char*)T.data(),T.size());if((size_t)f.gcount()!=T.size())return puts("table size"),1;}
 // 1. the table positions that are safe for S form a closed set
 size_t nt=0,bad=0;vector<M> l;for(auto&q:cfg){size_t n=1250;for(size_t i=0;i<q.size();i++)n*=25;for(size_t i=0;i<n;i++){Bd b;memset(b.a,'.',25);size_t r=i;bool ok=true;string all="Kk"+q;int sq[4];for(int j=all.size()-1;j>=0;j--){sq[j]=r%25;r/=25;}b.white=r==0;for(size_t j=0;j<all.size();j++){if(b.a[sq[j]]!='.')ok=false;b.a[sq[j]]=all[j];if(up(all[j])=='P'&&(sq[j]<5||sq[j]>=20))ok=false;}
   if(!ok||inch(b,!b.white))continue;if(q.size()==2&&q[0]==q[1]&&sq[2]>sq[3])continue;if(!tsafe(b))continue;nt++;legal(b,l);if(b.white==SW){if(l.empty()){if(inch(b,SW))bad++;continue;}bool g=false;for(M&m:l)if(tsafe(play(b,m))){g=true;break;}if(!g)bad++;}else for(M&m:l)if(!tsafe(play(b,m))){bad++;break;}}}
 printf("table positions safe for %s: %zu, failures %zu\n",v[1],nt,bad);fflush(stdout);if(bad)return 1;
 // 2. the listed set
 struct R{K128 k;};vector<K128> ks;auto rd=[&](const string&s,Bd&b,M&m){int i=20;size_t p=0;for(;s[p]!=' ';p++){char h=s[p];if(h=='/')i-=10;else if(h>='1'&&h<='5')for(int k=0;k<h-'0';k++)b.a[i++]='.';else b.a[i++]=h;}b.white=s[p+1]=='w';int f,t,q;if(sscanf(s.c_str()+p+2,"%d %d %d",&f,&t,&q)!=3)exit(3);m={f,t,(char)(q?".NBRQ"[q]:0)};};
 string s;{ifstream f(v[2]);while(getline(f,s)){Bd b;M m;rd(s,b,m);if(b.white!=SW)return puts("side"),1;ks.push_back(key(b));}}sort(ks.begin(),ks.end());ks.erase(unique(ks.begin(),ks.end()),ks.end());
 auto in=[&](const Bd&b){return binary_search(ks.begin(),ks.end(),key(b));};
 // safe(b), S to move: in the set, or the other side has only its king, or safe by the tables
 auto safe=[&](const Bd&b){return bare(b,!SW)||(men(b)<=4&&tsafe(b))||in(b);};
 size_t n=0,rep=0,stale=0;vector<M> r;ifstream f(v[2]);while(getline(f,s)){Bd b;M m;rd(s,b,m);n++;legal(b,l);if(m.f<0){if(!l.empty()||inch(b,SW)){puts(("bad end "+s).c_str());return 1;}stale++;continue;}bool g=false;for(M&x:l)g|=x.f==m.f&&x.t==m.t&&x.pr==m.pr;if(!g){puts(("illegal "+s).c_str());return 1;}Bd y=play(b,m);if(bare(y,!SW)||(men(y)<=4&&tsafe(y)))continue;legal(y,r);for(M&x:r){rep++;if(!safe(play(y,x))){puts(("open "+s).c_str());return 1;}}}
 Bd b;M m;rd("rnbqk/ppppp/5/PPPPP/RNBQK w 0 0 0",b,m);bool ok=true;if(SW)ok=safe(b);else{legal(b,l);for(M&x:l)ok&=safe(play(b,x));}
 printf("set %zu positions, %zu replies, %zu stalemates; start position covered: %s\n",n,rep,stale,ok?"yes":"NO");puts(ok?"VERIFIED: this side never loses from the start position":"FAILED");return !ok;}
