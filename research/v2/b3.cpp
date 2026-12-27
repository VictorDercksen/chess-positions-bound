#include "eng.hpp"
static const u64 CORN=0x8100000000000081ull;struct Rl{int k,s,o;};
struct Out{bool ok;int m[2];bool h[2];u64 P0;string why;};
// from a closing pattern to: all neighbour squares closed (corners may stay empty), everything else absorbed
static Out g1(int a,int b,const vector<Rl>&r,int pt,const Reg&start){Out o;o.ok=false;o.m[0]=o.m[1]=0;o.h[0]=o.h[1]=false;St S;S.K[0]=a;S.K[1]=b;S.F=0;S.R=start.R;S.w=start.w;memset(S.col,2,64);memset(S.nk,0,64);int n=r.size();vector<char> st(n);u64 kn=0;
  for(int i=0;i<n;i++){if(pt>>i&1)st[i]=0,S.F|=1ull<<r[i].s,S.nk[r[i].s]|=1<<r[i].k;else if(r[i].o>=0)st[i]=1,S.F|=1ull<<r[i].o,S.nk[r[i].o]|=1<<r[i].k,kn|=1ull<<r[i].s;else st[i]=2,kn|=1ull<<r[i].s;}
  if(kn&S.F){o.why="clash";return o;}S.U=~(S.F|kn|S.R|1ull<<a|1ull<<b);if(!safe(S)){o.why="unsafe";return o;}
  if(maxmen(S)>pc(S.R)-8){o.why="capacity";return o;}absorbU(S);o.P0=~(S.U|S.F|kn|1ull<<a|1ull<<b);
  for(int guard=0;guard<40;guard++){absorbU(S);bool done=true,prog=false;for(int i=0;i<n;i++){u64 s=1ull<<r[i].s;if(S.F&s)continue;if((CORN&s)&&st[i]==2)continue;done=false;}
    if(done){// hidden men at distance 2
      bool p=false;for(int i=0;i<n;i++)if(st[i]==1&&(S.F>>r[i].o&1)&&S.col[r[i].o]==2){bool nb=false;for(auto&t:r)if(t.s==r[i].o)nb=true;if(!nb&&absorbF(S,r[i].o)){regrow(S);p=true;}}if(p)continue;o.ok=true;return o;}
    for(int ps=0;ps<2&&!prog;ps++)for(int i=0;i<n&&!prog;i++){u64 s=1ull<<r[i].s;int c=r[i].k;if((S.F&s)||((CORN&s)&&st[i]==2))continue;bool q=canexit(S,0,c,r[i].s),R=canexit(S,1,c,r[i].s),N=canexit(S,3,c,r[i].s);if(att(S,0,r[i].s,1-c))continue;
       if(ps==0?(q&&R&&N):(q&&N)){put(S,r[i].s,c,true);o.m[c]++;if(ps)o.h[c]=true;if(!safe(S)){o.why="unsafe2";return o;}if(st[i]==1&&(S.F>>r[i].o&1)&&S.col[r[i].o]==2){bool nb=false;for(auto&t:r)if(t.s==r[i].o)nb=true;if(!nb)absorbF(S,r[i].o);}regrow(S);prog=true;}}
    if(!prog){o.why="stuck\n"+show(S);return o;}}
  o.why="loop";return o;}
int main(int c,char**v){ini();int md=atoi(v[1]),mode=atoi(v[2]);bool sh=c>3;auto in=[&](int s){return s%8>0&&s%8<7&&s/8>0&&s/8<7;};map<int,array<double,5>> Q;map<string,double> W;string firstbad;
 for(int a=0;a<64;a++)for(int b=0;b<64;b++){int x=a%8,y=a/8;if(x>3||y>x)continue;int ds=max(abs(a%8-b%8),abs(a/8-b/8));if(ds<md)continue;if(in(a)&&!in(b))continue;if((mode==0&&(in(b)||in(a)))||(mode==1&&in(a)==in(b))||(mode==2&&!in(a)))continue;
   vector<Rl> r;for(int k=0;k<2;k++){int z=k?b:a;for(int d=0;d<8;d++){int L=RL_[z][d];if(L)r.push_back({k,RAYS[z][d][0],L>1?RAYS[z][d][1]:-1});}}int n=r.size();mt19937 g(a*64+b);int cnt=min(1<<n,1024);double tot=0,ok=0,mm[2]={},hh=0;
   for(int it=0;it<cnt;it++){int pt=(1<<n)<=1024?it:0;double w=1;if((1<<n)<=1024)for(int i=0;i<n;i++)w*=pt>>i&1?.44:.56;else for(int i=0;i<n;i++)if(g()%100<44)pt|=1<<i;
     u64 F=0,kn=0;bool bad=false;for(int i=0;i<n;i++){if(pt>>i&1)F|=1ull<<r[i].s;else{kn|=1ull<<r[i].s;if(r[i].o>=0)F|=1ull<<r[i].o;}}if(F&kn)continue;tot+=w;(void)bad;
     vector<Reg> rs;regions(~(F|kn|1ull<<a|1ull<<b|KNA[a]|KNA[b]),rs);double best=1;int cc=0;Out o;for(auto&R:rs)if(pc(R.R)>=15){cc++;o=g1(a,b,r,pt,R);if(!o.ok){best=0;W[o.why.substr(0,6)]+=w;if(firstbad.empty()&&o.why[0]=='s')firstbad=nm(a)+nm(b)+" "+o.why;}}if(!cc)best=0,W["noreg"]+=w;if(best){ok+=w;mm[0]+=w*o.m[0];mm[1]+=w*o.m[1];hh+=w*(o.h[0]||o.h[1]);}}
   auto&q=Q[(in(a)+in(b))*10+ds];q[0]++;q[1]+=ok/tot;if(sh)printf("%s%s ok %.3f  own men used %.2f %.2f helper %.2f\n",nm(a).c_str(),nm(b).c_str(),ok/tot,mm[0]/max(ok,1e-9),mm[1]/max(ok,1e-9),hh/max(ok,1e-9));}
 for(auto&q:Q)printf("interior %d dist %d: pairs %.0f ok %.3f\n",q.first/10,q.first%10,q.second[0],q.second[1]/q.second[0]);for(auto&w:W)printf("%s: %.2f\n",w.first.c_str(),w.second);puts(firstbad.c_str());}
