// finds a set of positions in which side S never loses: S has a policy move, all replies stay in the set.
// positions are assumed safe until refuted, so cycles need no special care.
#include "eng.hpp"
#include "tb5.hpp"
static int S,DEP=5,TH=350,MG=60;static double done=0;static TB tb;static TB5 T5;
// value for the side to move of a position with at most 5 men, no bare king on the other side
static int tv(const Pos&x){if(TB::men(x)<=4)return tb.get(x);if(__builtin_popcount(x.o[S])==1)return x.t==S?1:3;return T5.get(x);}
static Eng*E;
static Pos mir(const Pos&x){auto m=[](B32 b){B32 r=0;for(;b;b&=b-1){int s=__builtin_ctz(b);r|=1u<<(s/5*5+4-s%5);}return r;};Pos y;for(int c=0;c<2;c++){y.o[c]=m(x.o[c]);for(int k=0;k<6;k++)y.p[c][k]=m(x.p[c][k]);}y.t=x.t;return y;}
static Pos canon(const Pos&x){Pos y=mir(x);return memcmp(&y,&x,sizeof x)<0?y:x;}
struct Node{Pos x;Mv m;int8_t st;int par;float w;};struct Ed{int p,nx;};
static vector<Node> N_;static vector<Ed> ED;static unordered_map<U,int> H;static vector<int> stk;static U refd=0,soft=0,tbh=0,rech=0;
// terminal test for a position with S to move: 1 safe, 0 lost, -1 open
static int term(const Pos&x){B32 opp=x.o[S^1];if(!(opp&(opp-1)))return 1;if(TB::men(x)<=5){int g=tv(x);tbh++;return g!=1;}return -1;}
static int find(const Pos&x){auto it=H.find(hsh(x));return it==H.end()?-1:it->second;}
// returns false if some reply is refuted; nw = number of new nodes
static bool replies(const Pos&y,vector<Pos>&r,int&nw){Mv l[200];Pos z[200];r.clear();nw=0;B32 opp=y.o[S^1];if(!(opp&(opp-1)))return true;if(TB::men(y)<=5)return tv(y)!=3;int n=legal(y,l,z);for(int i=0;i<n;i++){int t=term(z[i]);if(t==0)return false;if(t==1)continue;Pos c=canon(z[i]);int f=find(c);if(f>=0&&N_[f].st==2)return false;if(f<0)nw++;r.push_back(c);}return true;}
static vector<int> rq;
static void refute(int i){if(N_[i].st==2)return;N_[i].st=2;refd++;for(int e=N_[i].par;e>=0;e=ED[e].nx){int p=ED[e].p;if(N_[p].st==1){N_[p].st=0;rq.push_back(p);}}}
static void expand(int i){Pos x=N_[i].x;Mv l[200];Pos y[200];int n=legal(x,l,y);if(!n){if(chk(x,S))refute(i);else{N_[i].st=1;N_[i].m={-1,0,0,0};}return;}
 vector<vector<Pos>> R(n);vector<int> nw(n),ok(n),sc(n);int any=0,z=-1;for(int j=0;j<n;j++){ok[j]=replies(y[j],R[j],nw[j]);any+=ok[j];if(ok[j]&&!nw[j]&&z<0)z=j;}
 if(!any){refute(i);return;}int b=z;
 if(b<0){int bs=-32000,al;vector<int> o;for(int j=0;j<n;j++)if(ok[j])o.push_back(j);
  // best score among the moves still possible, then the move with fewest new positions that is nearly as good
  for(int d=2;d<DEP;d++){bs=-32000;for(size_t q=0;q<o.size();q++){int j=o[q];int s=q?-E->go(y[j],d,-bs-1,-bs,1,hsh(y[j])):-32001;if(!q||s>bs)s=-E->go(y[j],d,-32000,-bs,1,hsh(y[j]));if(!q||s>bs){bs=s;b=j;rotate(o.begin(),o.begin()+q,o.begin()+q+1);}}}
  if(bs<-TH){soft++;refute(i);return;}
  al=bs>20000?20000:bs-(bs>1000?400:MG);int bn=nw[b];stable_sort(o.begin(),o.end(),[&](int p,int q){return nw[p]<nw[q];});
  for(int j:o){if(nw[j]>=bn)break;int s=-E->go(y[j],DEP-1,-al,-al+1,1,hsh(y[j]));if(s>=al){b=j;break;}}}
 N_[i].m=l[b];N_[i].st=1;float w=N_[i].w;N_[i].w=0;if(!nw[b])done+=w;else w/=nw[b];for(auto&c:R[b]){U h=hsh(c);auto it=H.find(h);int f;if(it==H.end()){f=N_.size();N_.push_back({c,{-1,0,0,0},0,-1,w});H[h]=f;stk.push_back(f);}else f=it->second;ED.push_back({i,N_[f].par});N_[f].par=ED.size()-1;}}
int main(int a,char**v){init();zinit();S=v[1][0]=='b';DEP=atoi(v[2]);TH=atoi(v[3]);size_t lim=atof(v[4]);Pos r=parse(a>5?v[5]:START);{ifstream f("tb.bin",ios::binary);tb.layout(2);if(f){for(auto&q:tb.v)f.read((char*)q.data(),q.size());}else{tb.build(2);ofstream o("tb.bin",ios::binary);for(auto&q:tb.v)o.write((char*)q.data(),q.size());}}for(size_t c=0;c<T5.cf.size();c++){ifstream f("t5/"+to_string(c),ios::binary);T5.v[c].resize((TB5::NN+3)/4);f.read((char*)T5.v[c].data(),T5.v[c].size());if(!f){puts("missing table");return 1;}}fprintf(stderr,"tables done\n");E=new Eng(21);
 vector<Pos> root;if(r.t==S)root.push_back(canon(r));else{Mv l[200];Pos y[200];int n=legal(r,l,y);for(int i=0;i<n;i++)root.push_back(canon(y[i]));}
 for(auto&c:root){if(term(c)>=0)continue;H[hsh(c)]=N_.size();stk.push_back(N_.size());N_.push_back({c,{-1,0,0,0},0,-1,1.0f/root.size()});}size_t nr=N_.size();U it=0;time_t t0=time(0);
 while(!stk.empty()||!rq.empty()){int i;if(!rq.empty()){i=rq.back();rq.pop_back();rech++;}else{i=stk.back();stk.pop_back();}if(N_[i].st!=0)continue;expand(i);if(++it%200000==0||it%20000==0&&it<200000){fprintf(stderr,"%lds nodes %zu stack %zu refuted %llu soft %llu rechoose %llu done %.5f\n",time(0)-t0,N_.size(),stk.size(),(long long)refd,(long long)soft,(long long)rech,done);}
  bool dead=false;for(size_t k=0;k<nr;k++)dead|=N_[k].st==2;if(dead){for(size_t k=0;k<nr;k++)printf("root %s state %d\n",fen(N_[k].x).c_str(),N_[k].st);printf("REFUTED root; nodes %zu\n",N_.size());return 1;}if(N_.size()>lim){puts("limit");break;}}
{map<int,int> h,hs;for(auto&n:N_){int o=__builtin_popcount(n.x.o[S^1]),m=__builtin_popcount(n.x.o[S]);h[o+m]++;hs[o]++;}fprintf(stderr,"men:");for(auto&q:h)fprintf(stderr," %d:%d",q.first,q.second);fprintf(stderr,"\nopp:");for(auto&q:hs)fprintf(stderr," %d:%d",q.first,q.second);fprintf(stderr,"\n");}
 // extract
 if(stk.empty()&&rq.empty()){vector<char> s(N_.size());vector<int> q;for(size_t k=0;k<nr;k++){s[k]=1;q.push_back(k);}size_t h=0;while(h<q.size()){Node&n=N_[q[h++]];if(n.st!=1){puts("BAD");return 2;}if(n.m.s<0)continue;Pos y=mk(n.x,n.m);vector<Pos> R;int w;if(!replies(y,R,w)||w){puts("BAD2");return 2;}for(auto&c:R){int f=find(c);if(!s[f]){s[f]=1;q.push_back(f);}}}
  printf("SAFE set closed: %zu positions (of %zu visited), refuted %llu\n",q.size(),N_.size(),(long long)refd);if(a>6){ofstream o(v[6]);for(int i:q)o<<fen(N_[i].x)<<" "<<(int)N_[i].m.s<<" "<<(int)N_[i].m.d<<" "<<(int)N_[i].m.pr<<"\n";}}
}
