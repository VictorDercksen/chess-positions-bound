// Frames with a pawn as a wall: wframe frame square colour -> JSON line (nodes, extra squares, ways out, exchanges)
#include "wq.h"
const M FULL=0xf3d; int CAPC=7; VI WL; bool isW(int s){return find(WL.begin(),WL.end(),s)!=WL.end();}
VI cw(int o){VI r;for(int q:S::cells(o))if(!isW(q))r.push_back(q);return r;}
int zn(int o){int n=0;for(int q:S::cells(o))n+=isW(q);return n;}
bool okZ(int o){int n=0;for(int i=0;i<16;i++)if(isW(o+8*(i/4)+i%4)){n++;int x=i%4,y=i/4;if(x>=1&&x<=2&&y>=1&&y<=2)return false;}return n<=1;}
VI minusv(const VI&a,const VI&b){VI r;for(int q:a)if(find(b.begin(),b.end(),q)==b.end())r.push_back(q);return r;}
bool adjW(int o,int p){VI a=cw(o),b=cw(p),s=minusv(a,b),n=minusv(b,a),v=minusv(a,s);int d=0,l=0,vd=0,vl=0;for(int q:s)(dk(q)?d:l)++;for(int q:v)(dk(q)?vd:vl)++;int t=zn(p)+n.size();return t<=zn(o)+(int)s.size()&&t<=5&&t<=3+d&&t<=3+l&&vd&&vl;}
struct Node{int o,p;VI s;};
struct F{S s;vector<Node> ns;SI reg;VI ex;map<int,map<int,array<VI,3>>> dummy;};
// possible contents: list of (colour,kind) of a mask
vector<pair<int,int>> cont(M m){vector<pair<int,int>> r;for(int c=0;c<2;c++)for(int k=N;k<=Q;k++)if(m&bt(c,k))r.push_back({c,k});return r;}
int main(int ac,char**av){init();char fr=av[1][0];for(int i=2;i+1<ac;i+=2)WL.push_back(atoi(av[i]));S s;s.frame(fr);rng.seed(1);
 for(int i=2;i+1<ac;i+=2)s.A0[atoi(av[i])]=atoi(av[i+1])==0?2:128;
 int wk=s.wk,bk=s.bk;SI nb{s.w1,s.w2,s.wd,s.b1,s.b2,s.bd};
 for(int w:WL)if(nb.count(w)||w==wk||w==bk||w==s.w1_||w==s.w2_||w==s.b1_||w==s.b2_){printf("bad square\n");return 1;}
 // windows
 VI ok;for(int y=0;y<5;y++)for(int x=0;x<5;x++){int o=8*y+x;if(!okZ(o))continue;bool g=true;for(int q:cw(o))if(s.A0[q]!=FULL)g=false;if(g)ok.push_back(o);}
 vector<Node> best;SI breg;
 for(int tr=0;tr<3000&&!ok.empty();tr++){vector<Node> ns;SI reg;int r=pick(ok);ns.push_back({r,0,cw(r)});for(int q:cw(r))reg.insert(q);VI in{r};bool ch=true;
  while(ch){ch=false;vector<Node> c0,c1;for(int o:ok){if(count(in.begin(),in.end(),o))continue;for(int p:in){if(!adjW(o,p)||!adjW(p,o))continue;VI sd=minusv(cw(o),cw(p));int nw=0;for(int q:cw(o))nw+=!reg.count(q);if(nw==0)c0.push_back({o,p,{}});else{bool all=true;for(int q:sd)if(reg.count(q))all=false;if(all)c1.push_back({o,p,sd});}}}
   auto&c=c0.empty()?c1:c0;if(c.empty())break;Node n=pick(c);ns.push_back(n);in.push_back(n.o);for(int q:n.s)reg.insert(q);ch=true;}
  if(reg.size()>breg.size()||(reg.size()==breg.size()&&ns.size()>best.size())){best=ns;breg=reg;}}
 VI ex;for(int q=0;q<64;q++)if(!breg.count(q)&&!nb.count(q)&&q!=wk&&q!=bk&&!isW(q))ex.push_back(q);
 auto cnt=[&](const char*e){printf("fail %s region %zu extra %zu nodes %zu\n",e,breg.size(),ex.size(),best.size());exit(1);};
 int men0=28; if((int)breg.size()+CAPC<men0+17)cnt("small");
 VI wins;for(auto&n:best)wins.push_back(n.o);
 // tempo placements
 vector<Tm> TT;for(int i=0;i<2;i++)for(int j=0;j<2;j++)TT.push_back({i?s.w2:s.w1,i?s.w2_:s.w1_,R,j?s.b2:s.b1,j?s.b2_:s.b1_,R});
 int ks[2]={wk,bk};
 auto safeM=[&](M*A,const Tm&T){if(A[T.a]!=1||A[T.a1]!=1||A[T.c]!=1||A[T.c1]!=1)return false;bool g=true;for(int x:{T.a,T.a1}){A[x]=48;for(int y:{T.c,T.c1}){A[y]=3072;g=calm(A,0,wk)&&calm(A,1,bk);A[y]=1;if(!g)break;}A[x]=1;if(!g)return false;}return true;};
 auto AT=[&](const Tm&T,M*A){for(int q=0;q<64;q++)A[q]=T.has(q)?1:s.A0[q];};
 for(auto&T:TT){M A[64];AT(T,A);if(!safeM(A,T))cnt("unsafe");}
 // a way of a man of one kind from x over empty squares; goal test; breadth first
 auto way=[&](M*A,const Tm&T,M m,int k,int x,const SI&goal,VI&w){Par r;r.p[x]=-1;deque<int>q{x};VI h;while(!q.empty()){int u=q.front();q.pop_front();if(goal.count(u)&&u!=x){w=r.way(u);return true;}hops(A,&T,k,u,h);for(int y:h){if(r.has(y))continue;A[y]=m;bool g=safeM(A,T);A[y]=1;if(g){r.p[y]=u;q.push_back(y);}}}return false;};
 auto winof=[&](const SI&z){for(int o:wins){VI c=cw(o);bool g=true;for(int q:z)if(!count(c.begin(),c.end(),q))g=false;int d=0,l=0;for(int q:z)(dk(q)?d:l)++;if(g&&d<=2&&l<=2)return o;}return -1;};
 // extra squares: order and ways out
 VI es;SI em;map<pair<int,int>,tuple<VI,int,int>> out; // (square,kind class)-> path, window, Z
 VI left=ex;while(!left.empty()){bool done=false;for(size_t i=0;i<left.size()&&!done;i++){int e=left[i];map<int,tuple<VI,int,int>> o;bool all=true;
   for(int cl=0;cl<3&&all;cl++){int k0=cl==0?R:cl==1?N:B;bool fd=false;// target square of the region
     VI tg(breg.begin(),breg.end());sort(tg.begin(),tg.end(),[&](int a,int b){auto d=[&](int q){return max(abs(q%8-e%8),abs(q/8-e/8));};return d(a)<d(b);});
     for(int z:tg){if(max(abs(z%8-e%8),abs(z/8-e/8))>4)break;int w=winof({z});VI pth;bool first=true,good=true;
       for(auto&T:TT){if(T.a==e||T.c==e)continue;if(T.a1==e||T.c1==e)continue;for(auto&ck:cont(s.A0[e])){int k=ck.second;if((k==N)!=(cl==1)||(k==B)!=(cl==2))continue;if(k==B&&dk(z)!=dk(e)){good=false;break;}
          M A[64];AT(T,A);A[e]=1;for(int q:em)A[q]=1;A[z]=1;M m=bt(ck.first,k);
          if(first){VI w2;if(!way(A,T,m,k==Q?R:k,e,SI{z},w2)){good=false;break;}pth=w2;first=false;}
          // check the path
          int x=e;for(int y:pth){VI h;hops(A,&T,k,x,h);if(!count(h.begin(),h.end(),y)){good=false;break;}A[y]=m;bool g=safeM(A,T);A[y]=1;if(!g){good=false;break;}x=y;}if(!good)break;}if(!good)break;}
       if(good&&w>=0){if(first)pth={z};o[cl]={pth,w,z};fd=true;break;}}
     if(!fd){bool need=false;for(auto&ck:cont(s.A0[e])){int k=ck.second;if((k==N)==(cl==1)&&(k==B)==(cl==2))need=true;}if(need)all=false;else o[cl]={VI{e},wins[0],e};}}
   if(all){for(auto&u:o)out[{e,u.first}]=u.second;es.push_back(e);em.insert(e);left.erase(left.begin()+i);done=true;}}
  if(!done){fprintf(stderr,"left:");for(int q:left)fprintf(stderr," %d",q);fprintf(stderr,"\n");cnt("out");}}
 // exchanges
 struct Xd{int v,y;VI Z,p1;VI p2[3];VI p3;};map<int,Xd> xd;
 auto trySq=[&](int sq,int king,int col,vector<int> Js,vector<Tm> Ts,Xd&res)->bool{int dx=(sq%8>king%8)-(sq%8<king%8),dy=(sq/8>king/8)-(sq/8<king/8);VI ln;int t=sq;while((t=sh(t,dx,dy))>=0)ln.push_back(t);
   VI near;for(int q:breg)if(max(abs(q%8-sq%8),abs(q/8-sq/8))<=3)near.push_back(q);
   VI must;for(int st:ln){if(isW(st))return false;bool stR=breg.count(st);if(!stR&&!em.count(st))return false;
    for(int o:wins){VI c=cw(o),nr;for(int q:near)if(count(c.begin(),c.end(),q))nr.push_back(q);if(stR&&!count(c.begin(),c.end(),st))continue;
     for(int y:nr){if(stR&&y!=st)continue;if(Js[0]==B&&(dk(y)!=dk(sq)||dk(st)!=dk(sq)))continue;
      // choose Z among subsets with at most 3 squares
      vector<VI> Zs{{}};for(int a:nr)if(a!=y){Zs.push_back({a});for(int b:nr)if(b>a&&b!=y){Zs.push_back({a,b});for(int d:nr)if(d>b&&d!=y)Zs.push_back({a,b,d});}}
      stable_sort(Zs.begin(),Zs.end(),[](const VI&a,const VI&b){return a.size()<b.size();});
      for(auto&Z:Zs){int d=dk(y),l=!dk(y);for(int q:Z)(dk(q)?d:l)++;if(d>2||l>2)continue;bool ms=true;for(int q:must)if(!count(Z.begin(),Z.end(),q)&&q!=y)ms=false;if(!ms)continue;Xd r;r.v=o;r.y=y;r.Z=Z;bool good=true,f1=true;bool f2[3]={true,true,true};
       for(auto&T:Ts){for(int J:Js){M A[64];AT(T,A);A[y]=1;for(int q:em)A[q]=1;for(int q:Z)A[q]=1;M mj=bt(col,J);int kk=J==Q?R:J;
         if(f1){if(st==y)r.p1={};else if(!way(A,T,mj,kk,y,SI{st},r.p1)){good=false;break;}f1=false;}
         {int x=y;for(int q:r.p1){VI h;hops(A,&T,J,x,h);if(!count(h.begin(),h.end(),q)){good=false;break;}A[q]=mj;bool g=safeM(A,T);A[q]=1;if(!g){good=false;break;}x=q;}if(!good)break;}
         A[st]=mj;if(!safeM(A,T)){good=false;break;}
         for(auto&ck:cont(s.A0[sq])){int k=ck.second;if(ck.first==col&&k==J)continue;int cl=k==N?1:k==B?2:0;M B2[64];memcpy(B2,A,sizeof A);B2[sq]=1;B2[st]=mj;M m=bt(ck.first,k);
          SI goal;for(int q:Z)if(q!=st&&(k!=B||dk(q)==dk(sq)))goal.insert(q);if(y!=st&&(k!=B||dk(y)==dk(sq)))goal.insert(y);
          if(f2[cl]){if(!way(B2,T,m,k==Q?R:k,sq,goal,r.p2[cl])){good=false;break;}f2[cl]=false;}
          int x=sq;for(int q:r.p2[cl]){VI h;hops(B2,&T,k,x,h);if(!count(h.begin(),h.end(),q)){good=false;break;}B2[q]=m;bool g=safeM(B2,T);B2[q]=1;if(!g){good=false;break;}x=q;}if(!good)break;
          B2[x]=m;if(!safeM(B2,T)){good=false;break;}
          // the shield comes in
          B2[st]=1;VI h;hops(B2,&T,J,st,h);if(!count(h.begin(),h.end(),sq)){good=false;break;}B2[sq]=mj;if(!safeM(B2,T)){good=false;break;}}
         if(!good)break;}if(!good)break;}
       if(good){r.p3={sq};for(int c3=0;c3<3;c3++)if(f2[c3])r.p2[c3]={y};res=r;return true;}}}}
    if(!em.count(st)){must.push_back(st);if(must.size()>2)return false;}}
   return false;};
 VI sqs{s.w1,s.w2,s.wd,s.b1,s.b2,s.bd};for(int i=0;i<6;i++){vector<Tm> Ts;for(int t=0;t<4;t++){int a=t/2,b=t%2;if(i==0&&a==0)continue;if(i==1&&a==1)continue;if(i==3&&b==0)continue;if(i==4&&b==1)continue;Ts.push_back(TT[t]);}
  Xd r;bool diag=i==2||i==5;if(!trySq(sqs[i],i<3?wk:bk,i<3?0:1,diag?vector<int>{B}:vector<int>{R,Q},Ts,r)){char b[40];sprintf(b,"exchange %d",sqs[i]);cnt(b);}xd[sqs[i]]=r;}
 // two disjoint windows
 int b1=-1,b2=-1,bv=-1;for(int o:wins)for(int p:wins)if(o<p){VI a=cw(o),b=cw(p);if(minusv(a,b).size()!=a.size())continue;int v=a.size()+b.size();if(v>bv)bv=v,b1=o,b2=p;}
 if(bv<0)cnt("windows");
 printf("{\"frame\":\"%c\",\"walls\":[",fr);for(int i=2;i+1<ac;i+=2)printf("%s[%s,%s]",i>2?",":"",av[i],av[i+1]);printf("],\"reg\":%zu,\"nodes\":[",breg.size());for(int i=(int)best.size()-1;i>=0;i--)printf("%s[%d,%d,%s]",i+1<(int)best.size()?",":"",best[i].o,best[i].p,js(best[i].s).c_str());
 printf("],\"ex\":%s,\"out\":{",js(es).c_str());bool f=true;for(auto&u:out){printf("%s\"%d,%d\":[%s,%d,%d]",f?"":",",u.first.first,u.first.second,js(get<0>(u.second)).c_str(),get<1>(u.second),get<2>(u.second));f=false;}
 printf("},\"xd\":{");f=true;for(auto&u:xd){auto&r=u.second;printf("%s\"%d\":[%d,%d,%s,%s,%s,%s,%s,%s]",f?"":",",u.first,r.v,r.y,js(r.Z).c_str(),js(r.p1).c_str(),js(r.p2[0]).c_str(),js(r.p2[1]).c_str(),js(r.p2[2]).c_str(),js(r.p3).c_str());f=false;}
 printf("},\"wins\":[%d,%d,%d]}\n",b1,b2,bv);}
