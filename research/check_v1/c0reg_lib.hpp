// L3 for every region C0 (54 used configurations) with the author's parking order as certificate, else own search.
#define main region_main
#include "../check_lower/region.cpp"
#undef main
#include <fstream>
#include <sstream>
#include <cstdint>
struct C{int id,a,b,A0;B C0;vector<B> w;vector<int> ord;bool used;};
static bool certify(B R,int n,vector<B> st,const vector<int>&ord0,string&how){CD=CL=4;CN=n;Sys S=build(R);int w0=-1;for(size_t w=0;w<W.size();w++)if(W[w].m==st[0])w0=w;if(w0<0||!comp(S,w0)||(S.cover&R)!=R){how="cover";return false;}
 for(B x:st){int w=-1;for(size_t i=0;i<W.size();i++)if(W[i].m==x)w=i;if(w<0||!startok(S,w,R)){how="start";return false;}}
 {vector<int> ord;Sys T=S;B R1=R;bool ok=true;for(int s:ord0){if(allparked(ord,n))break;B R2=R1&~(1ULL<<s);setcaps(ord,s,n);Sys S2=build(R2);bool g=false;for(size_t w=0;w<W.size()&&!g;w++){if(!comp(S2,w))continue;if((S2.cover&R2)==R2&&(CURR=R1,setcaps(ord,-1,n),stepok(T,S2,s,ord,n)))g=true;}if(!g){ok=false;break;}ord.push_back(s);T=S2;R1=R2;}
  if(ok&&allparked(ord,n)){how="author order";return true;}}
 for(MODE=0;MODE<13;MODE++){vector<int> ord;if(park(R,S,ord,n,w0)){how="own order "+to_string(MODE);return true;}}how="park";return false;}
int main_c0(int ac,char**av){for(int i=0;i<64;i++)if((i%8+i/8)%2==0)DARK|=1ULL<<i;load();mkwins();vector<C> v;ifstream f("../lower/classV1.txt");string l;const string ST="a1g1 a1h1 a1h2 a1h4 a1h5 a1h7 a1h8 b1h2 b1h4 b1h5 b1h7 b1b8 b1d8 b1e8 b1g8 d1h5 ";
 while(getline(f,l)){istringstream is(l);string t;is>>t;if(t=="CLASS"){C c;int o;is>>c.a>>c.b>>o>>c.C0>>c.A0;c.id=v.size();c.used=ST.find(nm(c.a)+nm(c.b))!=string::npos;v.push_back(c);}else if(t=="W"){B x;while(is>>x)v.back().w.push_back(x);}else if(t=="ORD"){int x;while(is>>x)v.back().ord.push_back(x);}}
 int good=0,tot=0;for(auto&c:v)if(c.used){tot++;string how;bool ok=certify(c.C0,c.A0,c.w,c.ord,how);good+=ok;bool ds=true;for(size_t i=0;i<c.w.size();i++)for(size_t j=0;j<i;j++)if(c.w[i]&c.w[j])ds=false;for(B x:c.w)if(x&~c.C0)ds=false;printf("conf %d %s%s |C0| %d A0 %d: %s (%s)%s\n",c.id,nm(c.a).c_str(),nm(c.b).c_str(),P(c.C0),c.A0,ok?"OK":"FAIL",how.c_str(),ds?"":" WINDOWS NOT DISJOINT/INSIDE");fflush(stdout);}
 printf("good %d of %d\n",good,tot);}
