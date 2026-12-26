// Like phaseB, with dominoes as tempo gadgets, several accepted sets of filling kinds, and limits optimised for the final mass.
#include "phase.hpp"
#include <memory>
static const double qe=.58,own=.21,en=.21;
static double binle(int n,int k,double p){double s=0;for(int i=0;i<=k&&i<=n;i++)s+=exp(lgamma(n+1)-lgamma(i+1)-lgamma(n-i+1)+i*log(p)+(n-i)*log(1-p));return s;}
static void wins(u64 R,vector<int>&bestw){vector<int> c;for(int i=0;i<60;i++)if(!(WN[i].mask&~R))c.push_back(i);bestw.clear();function<void(size_t,u64,vector<int>&)> f=[&](size_t k,u64 u,vector<int>&v){if(v.size()>bestw.size())bestw=v;if(bestw.size()>=3||v.size()>=3)return;for(size_t i=k;i<c.size();i++)if(!(WN[c[i]].mask&u)){v.push_back(c[i]);f(i+1,u|WN[c[i]].mask,v);v.pop_back();if(bestw.size()>=3)return;}};vector<int> v;f(0,0,v);}
struct Row{vector<int> st;int g;/*ray gadget or -1*/int u;/*fills*/int acc;u64 X;double p;};
struct Cfg{vector<int> L;u64 C0=0;int A0=0;vector<int> W;vector<pair<int,int>> D;vector<Row> T[2];double mass=0;vector<int> ord;};
static unordered_map<u64,RLres> RC;static RLres&rlc(u64 R){auto it=RC.find(R);if(it!=RC.end())return it->second;return RC[R]=RL(R,min(20,pc(R)-8),false);}
static double pFill[4][6];
static int nsamp=0;
static void evalCfg(King K[2],u64 base,Cfg&c,int orb,bool full){c.mass=0;for(int i=0,k=0;i<2;i++)for(auto&r:K[i].r)r.L=c.L[k++];u64 A=limited(K[0]),B=limited(K[1]);if(A&B)return;u64 R0=base&~(A|B);
  double bg=0;u64 br=0;for(int q=0;q<=3;q++){u64 R=coreq(R0,q);if(!R)continue;vector<int> w;wins(R,w);if(w.empty())continue;double g=binle(pc(R),pc(R)-9,.42)*(1-pow(1-binle(12,6,.42),w.size()));if(g>bg){bg=g;br=R;}}
  if(bg==0)return;RLres&r0=rlc(br);if(!r0.ok||r0.amax<6)return;c.C0=r0.R;c.A0=r0.amax;c.ord=r0.ord;wins(c.C0,c.W);if(c.W.empty())return;
  // dominoes: greedy matching in the unused area
  u64 fz=~(c.C0|A|B|K[0].z|K[1].z|K[0].nb|K[1].nb|1ull<<K[0].k|1ull<<K[1].k);c.D.clear();{u64 f=fz;while(true){int bs=-1,bt=-1,bn=9;u64 q=f;while(q){int s=__builtin_ctzll(q);q&=q-1;int n=0,t0=-1;for(int d=0;d<8;d+=2){int X=s%8+DX8[d],Y=s/8+DY8[d];if((X|Y)&~7)continue;if(f>>(Y*8+X)&1){n++;t0=Y*8+X;}}if(n&&n<bn){bn=n;bs=s;bt=t0;}}if(bs<0)break;f&=~(1ull<<bs|1ull<<bt);c.D.push_back({bs,bt});}}
  if(c.D.size()>6)c.D.resize(6);
  double sp=1-pow(1-binle(12,6,.42),c.W.size());
  auto run=[&](bool store)->double{u64 dm=0;for(auto&d:c.D)dm|=1ull<<d.first|1ull<<d.second;double PD=1-pow(1-2*.105*.58,(double)c.D.size());double side[2]={0,0};
    for(int i=0;i<2;i++){King&Q=K[i];int n=Q.r.size();vector<int> st(n,0);u64 stat=dm|1ull<<K[0].k|1ull<<K[1].k;if(i==0)stat|=B;else{stat|=K[0].nb;for(auto&r:K[0].r)if(r.L>=2)stat|=1ull<<r.sq[1];}if(store)c.T[i].clear();
      map<pair<vector<int>,int>,Fill> memo;
      function<void(int,double,int)> rec=[&](int k,double p,int g){if(p<1e-7&&!store)return;if(k==n){u64 s2=stat;if(g>=0)s2|=1ull<<Q.r[g].sq[1];int u=0;for(int j=0;j<n;j++)if(st[j]&&!(st[j]==8&&sealed(Q,Q.r[j])))u++;Fill f;static const int accs[5]={11,3,9,10,1};double bv=0;Fill bf;for(int ai=0;ai<5;ai++){int acc=accs[ai];double pf=pFill[ai==4?1:ai==0?3:2][min(u,5)];if(u==0)pf=1;if(pf<=bv)continue;f=fill(Q,st,s2,c.C0,K[0].z|K[1].z,K[1-i].z,ai==0?2:1,acc);if(f.ok){double v=pf*binle(pc(c.C0),c.A0-pc(f.X)-1,.42);if(v>bv){bv=v;bf=f;}if(u==0)break;}}
          if(bv<=0)return;double pp=p*bv*(g>=0?1:PD);side[i]+=pp;if(store)c.T[i].push_back({st,g,u,bf.acc,bf.X,pp});return;}
        auto&r=Q.r[k];int L=r.L,len=r.sq.size();double slide=0;for(int j=2;j<=L;j++)slide+=pow(qe,j-1)*own/2;double gg=L>=2?slide+own/2*qe:0,fn=own+en/2+slide-gg;st[k]=0;if(g<0&&L>=2){rec(k+1,p*gg,k);st[k]=0;rec(k+1,p*fn,g);}else rec(k+1,p*(fn+gg),g);
        for(int j=2;j<=L;j++){st[k]=j;rec(k+1,p*pow(qe,j-1)*(own/2+en/2),g);}if(L==len){st[k]=8;rec(k+1,p*pow(qe,len),g);}st[k]=0;};
      rec(0,1,-1);if(side[i]==0)return 0;}
    return side[0]*side[1]*sp*orb;};
  double m=run(false);bool ch=true;while(ch&&c.D.size()){ch=false;for(size_t i=0;i<c.D.size();i++){auto o=c.D;c.D.erase(c.D.begin()+i);double e=run(false);if(e>m*1.001){m=e;ch=true;break;}c.D=o;}}
  c.mass=m;if(full)c.mass=run(true);}
int main(int argc,char**argv){load("gc6b.txt");int only=argc>1?atoi(argv[1]):-1,hi=argc>2?atoi(argv[2]):only;double tl=argc>3?atof(argv[3]):30;
 // probability that C0 holds at least u men of the accepted kinds of the king's colour: a of |C0|~26 squares; model .42*.5*(share of kinds)
 for(int s=1;s<=3;s++)for(int u=0;u<6;u++)pFill[s][u]=1-(u?binle(26,u-1,.21*s/4.0):0);
 int id=0;double tot=0;FILE*out=fopen(argc>4?argv[4]:"classC.txt","a");
 for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(edge(a)&&edge(b)&&cheb(a,b)>=3&&canon(a,b)){id++;if(only>=0&&(id<only||id>hi))continue;clock_t t0=clock();RC.clear();King K[2]={mkKing(a),mkKing(b)};u64 base=~(K[0].nb|K[1].nb|K[0].z|K[1].z|1ull<<a|1ull<<b);vector<int> hard;
   for(int i=0;i<2;i++){u64 oth=K[1-i].nb|1ull<<K[1-i].k;for(auto&r:K[i].r){int L=0;while(L<(int)r.sq.size()&&!(oth>>r.sq[L]&1))L++;hard.push_back(L);}}
   int orb=orbit(a,b);Cfg bc;mt19937 rng(id);int n=hard.size();map<vector<int>,double> seen;
   auto ev=[&](vector<int> L){auto it=seen.find(L);Cfg c;c.L=L;if(it!=seen.end()){c.mass=it->second;return c;}evalCfg(K,base,c,orb,false);seen[L]=c.mass;return c;};
   int st=0;while((clock()-t0)/1e6<tl){vector<int> L(n);int mx=2+st%3;for(int i=0;i<n;i++)L[i]=st<3?min(hard[i],mx):1+rng()%hard[i];st++;Cfg cur=ev(L);bool ch=true;while(ch&&(clock()-t0)/1e6<tl){ch=false;vector<int> o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rng);for(int i:o)for(int l=1;l<=hard[i];l++)if(l!=cur.L[i]){auto L2=cur.L;L2[i]=l;Cfg c=ev(L2);if(c.mass>cur.mass*1.0001){cur=c;ch=true;}}
        if(!ch)for(int t=0;t<20&&!ch;t++){auto L2=cur.L;int i=rng()%n,j=rng()%n;L2[i]=1+rng()%hard[i];L2[j]=1+rng()%hard[j];Cfg c=ev(L2);if(c.mass>cur.mass*1.0001){cur=c;ch=true;}}}
      if(cur.mass>bc.mass)bc=cur;}
   if(bc.mass==0){printf("%d %c%d %c%d nothing\n",id,'a'+a%8,a/8+1,'a'+b%8,b/8+1);fflush(stdout);continue;}
   Cfg c;c.L=bc.L;evalCfg(K,base,c,orb,true);tot+=c.mass;printf("%d %c%d %c%d orb %d L ",id,'a'+a%8,a/8+1,'a'+b%8,b/8+1,orb);for(int i=0;i<n;i++)printf("%d%s",c.L[i],i+1==(int)K[0].r.size()?" ":"");printf(" C0 %d A0 %d W %zu D %zu rows %zu %zu mass %.4f evals %zu\n",pc(c.C0),c.A0,c.W.size(),c.D.size(),c.T[0].size(),c.T[1].size(),c.mass,seen.size());fflush(stdout);
   fprintf(out,"CLASS %d %d %d %llu %d\nL",a,b,orb,(unsigned long long)c.C0,c.A0);for(int l:c.L)fprintf(out," %d",l);fprintf(out,"\nW");for(int w:c.W)fprintf(out," %llu",(unsigned long long)WN[w].mask);fprintf(out,"\nORD");for(int s:c.ord)fprintf(out," %d",s);fprintf(out,"\nD");for(auto&d:c.D)fprintf(out," %d %d",d.first,d.second);fprintf(out,"\n");for(int i=0;i<2;i++){fprintf(out,"T %zu\n",c.T[i].size());for(auto&r:c.T[i]){for(int s:r.st)fprintf(out,"%d",s);fprintf(out," %d %d %d %llu\n",r.g,r.u,r.acc,(unsigned long long)r.X);}}fflush(out);}
 printf("total mass %.4f\n",tot);}
