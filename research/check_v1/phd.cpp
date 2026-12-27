// Phase D, own check: for each used configuration and each pair of tempo lines (ga,gb) in the tables: region with the two reserved squares, start window common with C0,
// Q or R of each side placed on dominoes t inside that region, node t without dead squares, all exchanges at t, replacement by rooks, link to the start pair of plan.log
#define main main_p
#include "plan.cpp"
#undef main
#include <fstream>
#include <sstream>
// squares that can be filled from C1 in the reverse of the exit order (a prefix of the order), by men of every kind
static u64 pfx(const Node&N,int k){u64 m=0;for(int i=0;i<k&&i<(int)N.ord.size();i++)m|=1ull<<N.ord[i];return m;}
int main(int ac,char**av){initg();L3::init();load("../lower/classV1.txt");D=allDom();map<string,u64> st;{ifstream f("plan.log");string l;while(getline(f,l)){istringstream is(l);string a,b;is>>a>>b;if(b!="start")continue;u64 T=0;while(is>>b&&b!="|")T|=1ull<<sq(b.c_str());st[a]=T;}}
 set<string> done;{ifstream f("phd.log");string l;while(getline(f,l)){istringstream is(l);string a,b;is>>a>>b;if(a=="conf")done.insert(b);}}FILE*out=fopen("phd.log","a");
 {TP e{Dom{7,6},Dom{63,62}},s{Dom{63,62},Dom{7,6}};if(done.empty())fprintf(out,"owner swap at a1a8 h1g1/h8g8: %d\n",change(0,56,e,s));fflush(out);}
 string cls;map<u64,int> good;for(auto&c:CF)if(isStart(c.a,c.b)){if(done.count(to_string(c.id)))continue;string cn=nm(c.a)+nm(c.b);if(!st.count(cn))continue;if(cn!=cls){good.clear();cls=cn;}u64 T0=st[cn];vector<TP> s0;for(auto&d:D)for(auto&e:D)if((dm(d)|dm(e))==T0&&!(dm(d)&dm(e)))s0.push_back({d,e});
  L3::Sys S;if(!L3::build(c.C0,{4,4,c.A0},S)){L3::TIE=12;L3::build(c.C0,{4,4,c.A0},S);L3::TIE=0;}vector<u64> W0;for(u64 w:starts(S))if(room(c.C0,0,-1,{w},c.A0))W0.push_back(w);
  set<int> G[2];for(int i=0;i<2;i++)for(auto&r:c.T[i])G[i].insert(r.first.back()-'0');int n=0,bad=0,dd=0;for(int ga:G[0])for(int gb:G[1]){n++;u64 T=1ull<<RAY[c.a][RI[c.a][ga]].s[1]|1ull<<RAY[c.b][RI[c.b][gb]].s[1];EFF=1;Node N=evalNode(c.a,c.b,T,26-openNb(c.a,c.b));EFF=0;string why;bool ok=false;
    if(!N.ok)why="region";else{if(N.dead)dd++;bool cw=false;for(u64 w:N.W)for(u64 x:W0)if(w==x)cw=true;if(!cw)why="window";else{vector<TP> cand;for(auto&d:D)for(auto&e:D)if(!((dm(d)|dm(e))&~N.C1)&&!(dm(d)&dm(e)))cand.push_back({d,e});shuffle(cand.begin(),cand.end(),rg);stable_sort(cand.begin(),cand.end(),[&](auto&x,auto&y){auto k=[&](const TP&t){auto it=good.find(tm(t));return it==good.end()?1:it->second?0:2;};return k(x)<k(y);});why="tempo";int tr=0;
      for(auto&t:cand){if(++tr>1500)break;const Node Q=node(c.a,c.b,tm(t));vector<u64> w;if(!Q.ok||Q.dead||!common(N,Q,w)||!room(N.C1|pfx(N,8),tm(t),-1,w,N.nf-2))continue;auto it=good.find(tm(t));if(it==good.end()){bool g=allExch(Q);if(g){ // rooks: put a free rook on another domino x inside C1 (own side first, then the other), then link to the start pair
           bool h=false;for(int z=0;z<200&&!h;z++){Dom x=D[rg()%D.size()],y=D[rg()%D.size()];if((dm(x)|dm(y))&~Q.C1||(dm(x)&dm(y)))continue;const Node Q1=node(c.a,c.b,dm(x)|dm(t[1])),Q2=node(c.a,c.b,dm(x)|dm(y));vector<u64> w1,w2;if(!Q1.ok||Q1.dead||!Q2.ok||Q2.dead)continue;if(dm(y)&~Q1.C1)continue;if(!common(Q,Q1,w1)||!common(Q1,Q2,w2))continue;if(!room(Q.C1&(Q1.C1|Q1.S),dm(x),-1,w1,Q.nf-1)||!room(Q1.C1&(Q2.C1|Q2.S),dm(y),-1,w2,Q1.nf-1))continue;for(auto&s:s0)if(!h&&change(c.a,c.b,{x,y},s))h=true;}g=h;}
         good[tm(t)]=g;if(!g)continue;}else if(!it->second)continue;ok=true;break;}}}
    if(!ok){bad++;fprintf(out,"  conf %d lines %d %d: %s dead %s\n",c.id,ga,gb,why.c_str(),nms(N.dead).c_str());}}
  fprintf(out,"conf %d %s tempo pairs %d with dead squares %d bad %d\n",c.id,cn.c_str(),n,dd,bad);fflush(out);}
}
