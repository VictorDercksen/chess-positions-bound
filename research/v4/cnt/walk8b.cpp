// from the canonical arrangement of the home node (a1,a8,H) by king steps with full knowledge: which nodes are entered?  usage: walk8 w p a b
#define main main0
#include "trans8.cpp"
#undef main
static u64 EXTRA=0;static bool okt(int t){return edg(t)||(EXTRA>>t&1);}
int main(int ac,char**av){ini();u64 w=strtoull(av[1],0,16),p=strtoull(av[2],0,16);int a=sq(av[3]),b=sq(av[4]);if(ac>5)EXTRA=strtoull(av[5],0,16);T0=26-pc(w|p);St S;if(!closed(S,a,b,w,p)){puts("not closed");return 0;}purge(S);struct Nd{St S;Use u;int from;};vector<Nd> N;map<pair<int,int>,vector<int>> at;
 auto add=[&](const St&T,const Use&u,int fr){auto&L=at[{T.K[0],T.K[1]}];if(L.size()>=6)return;int tot=0;FOR(z,T.O)tot+=pc(T.id[z]);for(int i:L){const St&V=N[i].S;bool same=V.O==T.O&&V.mb==T.mb;if(same)FOR(z,T.O)if(V.id[z]!=T.id[z])same=false;if(same)return;}L.push_back(N.size());N.push_back({T,u,fr});};
 for(int way=0;way<8;way++){St Q=S;bkstart(Q);useclr();if(canonN(Q,way)){Use u;usefin();u=USE;St V=Q;if(parkall(V))add(Q,u,-1);}}
 printf("canonical states %zu\n",N.size());for(size_t i=0;i<N.size()&&N.size()<4000;i++){for(int c=0;c<2;c++)FOR(t,KA[N[i].S.K[c]])if(okt(t)&&dist(t,N[i].S.K[1-c])>=2)for(int o=0;o<3;o++){ORDER=o;St T,S1=N[i].S;useclr();if(!kingstep(S1,c,t,T,60,4000))continue;usefin();Use u=USE;u.mx(N[i].u);add(T,u,i);}}
 ORDER=0;printf("nodes entered %zu states %zu\n",at.size(),N.size());for(auto q:{"a8a1","h8h1","h1h8","a1h1","h1a1"}){auto it=at.find({sq(q),sq(q+2)});if(it==at.end()){printf("%s no\n",q);continue;}Use&u=N[it->second[0]].u;printf("%s yes q %d %d n8 %d %d\n",q,u.q[0][4],u.q[1][4],u.n8[0],u.n8[1]);}}
