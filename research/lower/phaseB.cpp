// For every class of king pairs: choose ray limits, the region C0, and list the ray states for which all empty neighbour squares can be filled.
#include "phase.hpp"
static double pray(int L,int len){double q=.58,s=0;for(int j=1;j<=L;j++)s+=pow(q,j-1)*.315;if(L==len)s+=pow(q,len);return s;}
static double binle(int n,int k,double p){double s=0;for(int i=0;i<=k&&i<=n;i++)s+=exp(lgamma(n+1)-lgamma(i+1)-lgamma(n-i+1)+i*log(p)+(n-i)*log(1-p));return s;}
// disjoint obstacle-free windows inside R (max 3)
static void wins(u64 R,vector<int>&bestw){vector<int> c;for(int i=0;i<60;i++)if(!(WN[i].mask&~R))c.push_back(i);bestw.clear();function<void(size_t,u64,vector<int>&)> f=[&](size_t k,u64 u,vector<int>&v){if(v.size()>bestw.size())bestw=v;if(bestw.size()>=3||v.size()>=3)return;for(size_t i=k;i<c.size();i++)if(!(WN[c[i]].mask&u)){v.push_back(c[i]);f(i+1,u|WN[c[i]].mask,v);v.pop_back();if(bestw.size()>=3)return;}};vector<int> v;f(0,0,v);}
int main(int argc,char**argv){load("gc6b.txt");int only=argc>1?atoi(argv[1]):-1;int id=0;double tot=0;FILE*out=fopen(only<0?"classes.txt":"class1.txt","w");
 for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(edge(a)&&edge(b)&&cheb(a,b)>=3&&canon(a,b)){id++;if(only>=0&&id!=only)continue;King K[2]={mkKing(a),mkKing(b)};
   u64 base=~(K[0].nb|K[1].nb|K[0].z|K[1].z|1ull<<a|1ull<<b);
   // hard limits: stop before the other king's capsule and king
   for(int i=0;i<2;i++){u64 oth=K[1-i].nb|1ull<<K[1-i].k;for(auto&r:K[i].r){int L=0;while(L<(int)r.sq.size()&&!(oth>>r.sq[L]&1))L++;r.L=L;}}
   vector<int*> lim;vector<int> hard;vector<Ray*> rp;for(int i=0;i<2;i++)for(auto&r:K[i].r){rp.push_back(&r);hard.push_back(r.L);r.L=min(r.L,2);}
   auto eval=[&](u64*Rout)->double{u64 A=limited(K[0]),B=limited(K[1]);if(A&B)return 0;u64 R0=base&~(A|B);double p=1;for(size_t i=0;i<rp.size();i++)p*=pray(rp[i]->L,rp[i]->sq.size());double bg=0;u64 br=0;for(int q=0;q<=3;q++){u64 R=coreq(R0,q);if(!R)continue;vector<int> w;wins(R,w);if(w.empty())continue;double g=binle(pc(R),pc(R)-12,.42)*(1-pow(1-binle(12,6,.42),w.size()));if(g>bg){bg=g;br=R;}}if(Rout)*Rout=br;return p*bg;};
   double cur=eval(nullptr);bool ch=true;while(ch){ch=false;for(size_t i=0;i<rp.size();i++){int o=rp[i]->L,bl=o;for(int L=1;L<=hard[i];L++)if(L!=o){rp[i]->L=L;double e=eval(nullptr);if(e>cur*1.0001){cur=e;bl=L;ch=true;}}rp[i]->L=bl;}
     // pairs: shorten one, lengthen another
     if(!ch)for(size_t i=0;i<rp.size()&&!ch;i++)for(size_t j=0;j<rp.size()&&!ch;j++)if(i!=j&&rp[i]->L>1&&rp[j]->L<hard[j]){int oi=rp[i]->L,oj=rp[j]->L;for(int li=1;li<oi&&!ch;li++)for(int lj=oj+1;lj<=hard[j]&&!ch;lj++){rp[i]->L=li;rp[j]->L=lj;double e=eval(nullptr);if(e>cur*1.0001){cur=e;ch=true;}}if(!ch){rp[i]->L=oi;rp[j]->L=oj;}}}
   u64 C0=0;double e=eval(&C0);if(e==0){printf("%c%d %c%d no region\n",'a'+a%8,a/8+1,'a'+b%8,b/8+1);continue;}
   RLres r0=RL(C0,min(20,pc(C0)-9),false);if(!r0.ok){printf("%c%d %c%d RL fails\n",'a'+a%8,a/8+1,'a'+b%8,b/8+1);continue;}C0=r0.R;vector<int> w;wins(C0,w);
   u64 A=limited(K[0]),B=limited(K[1]);double pw[2]={0,0};long ngood[2]={0,0},nall[2]={0,0};vector<string> tab[2];double sx=0;
   // which gadget rays are possible (L>=2)
   for(int i=0;i<2;i++){King&Q=K[i];int n=Q.r.size();vector<int> st(n,0);u64 other=i==0?B:A;u64 cap0=0;
     // order of filling: king 0 first (box of king 1 untouched), then king 1 (capsule 0 complete, squares m of king 0 untouched)
     u64 stat;if(i==0)stat=B|1ull<<b|1ull<<a;else{stat=1ull<<a|1ull<<b|K[0].nb;for(auto&r:K[0].r)if(r.L>=2)stat|=1ull<<r.sq[1];}
     function<void(int,double,int)> rec=[&](int k,double p,int g){if(k==n){nall[i]++;if(g<0)return;/* no gadget */u64 s2=stat|1ull<<Q.r[g].sq[1];Fill f=fill(Q,st,s2,C0,K[0].z|K[1].z,K[1-i].z,3);if(!f.ok)return;ngood[i]++;pw[i]+=p;sx+=p*pc(f.X);string t;for(int j=0;j<n;j++)t+=char('0'+(j==g?9:st[j]));t+=" ";t+=to_string(pc(f.X));u64 y=f.X;while(y){int s=__builtin_ctzll(y);y&=y-1;t+=",";t+=to_string(s);}tab[i].push_back(t);return;}
       auto&r=Q.r[k];int L=r.L,len=r.sq.size();
       // probabilities (model): filled by adjacent man .315 ; slide in from j: .58^(j-1)*.105 ; bad at j: .58^(j-1)*.21; gadget: slide any or adjacent slider (.105) with next square empty
       double slide=0;for(int j=2;j<=L;j++)slide+=pow(.58,j-1)*.105;double gg=L>=2?slide+.105*.58:0,fn=.315+slide-gg;
       if(g<0&&L>=2){st[k]=0;rec(k+1,p*gg,k);st[k]=0;rec(k+1,p*fn,g);}else{st[k]=0;rec(k+1,p*(fn+gg),g);}
       for(int j=2;j<=L;j++){st[k]=j;rec(k+1,p*pow(.58,j-1)*.21,g);}
       if(L==len){st[k]=8;rec(k+1,p*pow(.58,len),g);}st[k]=0;};
     rec(0,1,-1);}
   double m=orbit(a,b)*pw[0]*pw[1]*binle(pc(C0),r0.amax-1,.42)*(1-pow(1-binle(12,6,.42),w.size()));tot+=m;
   printf("%d %c%d %c%d orb %d limits",id,'a'+a%8,a/8+1,'a'+b%8,b/8+1,orbit(a,b));for(int i=0;i<2;i++){printf(" ");for(auto&r:K[i].r)printf("%d",r.L);}printf(" C0 %d A0 %d win %zu good %ld/%ld %ld/%ld p %.3f %.3f mean X %.2f mass %.5f\n",pc(C0),r0.amax,w.size(),ngood[0],nall[0],ngood[1],nall[1],pw[0],pw[1],sx/(pw[0]+pw[1]),m);fflush(stdout);
   fprintf(out,"CLASS %d %d %d %llu %d",a,b,orbit(a,b),(unsigned long long)C0,r0.amax);fprintf(out," %zu",w.size());for(int i:w)fprintf(out," %llu",(unsigned long long)WN[i].mask);fprintf(out,"\nL");for(int i=0;i<2;i++)for(auto&r:K[i].r)fprintf(out," %d",r.L);fprintf(out,"\nORD");for(int s:r0.ord)fprintf(out," %d",s);fprintf(out,"\n");for(int i=0;i<2;i++){fprintf(out,"T %zu\n",tab[i].size());for(auto&t:tab[i])fprintf(out,"%s\n",t.c_str());}fflush(out);}
 printf("total mass %.4f of %d king pairs\n",tot,756);}
