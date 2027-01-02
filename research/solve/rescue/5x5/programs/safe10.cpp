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
struct Node{Pos x;Mv m;int8_t st;int par;float w;int org;array<int,6> er;};static const int LV[6]={7,8,9,10,12,14};static double LB[6]={3e3,8e3,2e4,5e4,1.5e5,4e5};static double LM=1;static int CUR=-1;static vector<int> BU;static int BUD=5000,EM=7;static U over=0;struct Ed{int p,nx;};
static vector<Node> N_;static vector<Ed> ED;static unordered_map<U,int> H;static vector<int> stk;static U refd=0,soft=0,tbh=0,rech=0;
// terminal test for a position with S to move: 1 safe, 0 lost, -1 open
static int term(const Pos&x){B32 opp=x.o[S^1];if(!(opp&(opp-1)))return 1;if(TB::men(x)<=5){int g=tv(x);tbh++;return g!=1;}return -1;}
static int find(const Pos&x){auto it=H.find(hsh(x));return it==H.end()?-1:it->second;}
// returns false if some reply is refuted; nw = number of new nodes
static bool replies(const Pos&y,vector<Pos>&r,int&nw){Mv l[200];Pos z[200];r.clear();nw=0;B32 opp=y.o[S^1];if(!(opp&(opp-1)))return true;if(TB::men(y)<=5)return tv(y)!=3;int n=legal(y,l,z);for(int i=0;i<n;i++){int t=term(z[i]);if(t==0)return false;if(t==1)continue;Pos c=canon(z[i]);int f=find(c);if(f>=0&&N_[f].st==2)return false;if(f<0)nw++;r.push_back(c);}return true;}

struct Hook{vector<TTE> tt;U mask,nodes=0;Hook(int lg):tt(1ull<<lg),mask((1ull<<lg)-1){}
 // static view for S: material, then few enemy men, then few men
 static int ev(const Pos&x){int e=Eng::ev(x);if(x.t!=S)e=-e;int o=__builtin_popcount(x.o[S^1]),m=__builtin_popcount(x.o[S]);e+=-25*o-10*m;return x.t==S?e:-e;}
 int known(const Pos&x,int ply){B32 op=x.o[S^1];int g=0;if(!(op&(op-1)))g=1;else if(TB::men(x)<=5){int v=tv(x);g=(x.t==S?v!=1:v!=3)?1:-1;}else if(x.t==S){int f=find(canon(x));if(f>=0)g=N_[f].st==2?-1:1;}if(!g)return 0;int s=g>0?25000-ply:-25000+ply;return x.t==S?s:-s;}
 int qs(const Pos&x,int a,int b,int ply){nodes++;int e=ev(x);if(e>=b)return e;if(e>a)a=e;Mv l[200];int n=gen(x,l),sc[200],m=0;for(int i=0;i<n;i++)if(Eng::cap(x,l[i])||l[i].pr==Q){sc[m]=Eng::ord(x,l[i]);l[m++]=l[i];}
  for(int i=0;i<m;i++){int j=i;for(int k=i+1;k<m;k++)if(sc[k]>sc[j])j=k;swap(l[i],l[j]);swap(sc[i],sc[j]);Pos y=mk(x,l[i]);if(chk(y,x.t))continue;int s=-qs(y,-b,-a,ply+1);if(s>e){e=s;if(s>a){a=s;if(s>=b)return s;}}}return e;}
 int go(const Pos&x,int d,int a,int b,int ply){if(ply){int k=known(x,ply);if(k)return k;}if(d<=0)return qs(x,a,b,ply);nodes++;bool ic=chk(x,x.t);U h=hsh(x);TTE&t=tt[h&mask];Mv hm{-1,0,0,0};if(t.k==h){hm=t.m;if(t.d>=d&&ply&&abs(t.s)<20000){int s=t.s;if(t.f==0||(t.f==1&&s>=b)||(t.f==2&&s<=a))return s;}}
  Mv l[200];int n=gen(x,l),sc[200],best=-32000,a0=a,lg=0;Mv bm=hm;for(int i=0;i<n;i++)sc[i]=(l[i].s==hm.s&&l[i].d==hm.d&&l[i].pr==hm.pr)?1<<20:Eng::ord(x,l[i]);
  for(int i=0;i<n;i++){int j=i;for(int k=i+1;k<n;k++)if(sc[k]>sc[j])j=k;swap(l[i],l[j]);swap(sc[i],sc[j]);Pos y=mk(x,l[i]);if(chk(y,x.t))continue;lg++;int s;if(lg==1)s=-go(y,d-1,-b,-a,ply+1);else{s=-go(y,d-1,-a-1,-a,ply+1);if(s>a&&s<b)s=-go(y,d-1,-b,-a,ply+1);}
   if(s>best){best=s;bm=l[i];if(s>a){a=s;if(s>=b)break;}}}
  if(!lg){if(!ic)return x.t==S?25000-ply:-25000+ply;return -30000+ply;}tt[h&mask]={h,(int16_t)best,(int8_t)d,(int8_t)(best>=b?1:best<=a0?2:0),bm};return best;}
};
static Hook*HK;static U hooked=0;
static vector<int> rq;
static void refute(int i){if(N_[i].st==2)return;N_[i].st=2;refd++;for(int e=N_[i].par;e>=0;e=ED[e].nx){int p=ED[e].p;if(N_[p].st==1){N_[p].st=0;rq.push_back(p);}}}
static void expand(int i){Pos x=N_[i].x;Mv l[200];Pos y[200];int n=legal(x,l,y);if(!n){if(chk(x,S))refute(i);else{N_[i].st=1;N_[i].m={-1,0,0,0};}return;}
 vector<vector<Pos>> R(n);vector<int> nw(n),ok(n),sc(n);int any=0,z=-1;for(int j=0;j<n;j++){ok[j]=replies(y[j],R[j],nw[j]);any+=ok[j];if(ok[j]&&!nw[j]&&z<0)z=j;}
 if(!any){refute(i);return;}int b=z;
 int xd=0;if(b<0){double fr=0;for(int q=0;q<6;q++)if(N_[i].er[q]>=0)fr=max(fr,BU[N_[i].er[q]]/(LB[q]*LM));if(fr>1){over++;refute(i);return;}xd=fr>.5?3:fr>.2?2:fr>.05?1:0;}
 if(b<0){int bs=0;for(int d=2;d<=DEP+xd;d++){N_[i].st=2;bs=HK->go(x,d,-32000,32000,0);N_[i].st=0;if(bs>20000||bs<-20000)break;}
  if(bs>20000)hooked++;if(bs<-TH-25*__builtin_popcount(x.o[S^1])-10*__builtin_popcount(x.o[S])){soft++;refute(i);return;}
  Mv q=HK->tt[hsh(x)&HK->mask].m;for(int j=0;j<n;j++)if(l[j].s==q.s&&l[j].d==q.d&&l[j].pr==q.pr)b=j;
  if(b<0||!ok[b]){soft++;refute(i);return;}}
 N_[i].m=l[b];N_[i].st=1;float w=N_[i].w;N_[i].w=0;if(!nw[b])done+=w;else w/=nw[b];for(auto&c:R[b]){U h=hsh(c);auto it=H.find(h);int f;if(it==H.end()){f=N_.size();{auto er=N_[i].er;int m=TB::men(c);for(int q=0;q<6;q++){if(m<=LV[q]&&er[q]<0){er[q]=BU.size();BU.push_back(0);}if(er[q]>=0)BU[er[q]]++;}N_.push_back({c,{-1,0,0,0},0,-1,w,i,er});}H[h]=f;stk.push_back(f);}else f=it->second;ED.push_back({i,N_[f].par});N_[f].par=ED.size()-1;}}
int main(int a,char**v){init();zinit();S=v[1][0]=='b';if(getenv("LM"))LM=atof(getenv("LM"));if(getenv("EM"))EM=atoi(getenv("EM"));DEP=atoi(v[2]);TH=atoi(v[3]);size_t lim=atof(v[4]);Pos r=parse(a>5?v[5]:START);{ifstream f("tb.bin",ios::binary);tb.layout(2);if(f){for(auto&q:tb.v)f.read((char*)q.data(),q.size());}else{tb.build(2);ofstream o("tb.bin",ios::binary);for(auto&q:tb.v)o.write((char*)q.data(),q.size());}}for(size_t c=0;c<T5.cf.size();c++){ifstream f("t5/"+to_string(c),ios::binary);T5.v[c].resize((TB5::NN+3)/4);f.read((char*)T5.v[c].data(),T5.v[c].size());if(!f){puts("missing table");return 1;}}fprintf(stderr,"tables done\n");E=new Eng(4);HK=new Hook(21);
 vector<Pos> root;if(r.t==S)root.push_back(canon(r));else{Mv l[200];Pos y[200];int n=legal(r,l,y);for(int i=0;i<n;i++)root.push_back(canon(y[i]));}
 for(auto&c:root){if(term(c)>=0)continue;H[hsh(c)]=N_.size();stk.push_back(N_.size());N_.push_back({c,{-1,0,0,0},0,-1,1.0f/root.size(),-1,{-1,-1,-1,-1,-1,-1}});}size_t nr=N_.size();U it=0;time_t t0=time(0);
 while(!stk.empty()||!rq.empty()){int i;if(!rq.empty()){i=rq.back();rq.pop_back();rech++;}else{i=stk.back();stk.pop_back();}if(N_[i].st!=0)continue;expand(i);if(++it%200000==0||it%20000==0&&it<200000){fprintf(stderr,"%lds nodes %zu stack %zu refuted %llu soft %llu rechoose %llu hooked %llu done %.5f big %zu endings %zu over %llu\n",time(0)-t0,N_.size(),stk.size(),(long long)refd,(long long)soft,(long long)rech,(long long)hooked,done,(size_t)count_if(N_.begin(),N_.end(),[](const Node&n){return TB::men(n.x)>=8;}),BU.size(),(long long)over);}
  if(it==150000||it%1000000==0){vector<int> c;for(int j=i;j>=0;j=N_[j].org)c.push_back(j);reverse(c.begin(),c.end());fprintf(stderr,"path length %zu\n",c.size());map<int,int> last;vector<int> sub(N_.size(),1);for(size_t j=N_.size();j-->0;)if(N_[j].org>=0)sub[N_[j].org]+=sub[j];for(size_t j=0;j<c.size()&&j<45;j++){Node&n=N_[c[j]];fprintf(stderr,"  %s  eval %d sub %d move %c%d%c%d\n",fen(n.x).c_str(),Eng::ev(n.x),sub[c[j]],'a'+n.m.s%5,n.m.s/5+1,'a'+n.m.d%5,n.m.d/5+1);}}
  bool dead=false;for(size_t k=0;k<nr;k++)dead|=N_[k].st==2;if(dead){for(size_t k=0;k<nr;k++)printf("root %s state %d\n",fen(N_[k].x).c_str(),N_[k].st);printf("REFUTED root; nodes %zu\n",N_.size());return 1;}if(N_.size()>lim){puts("limit");break;}}
{map<int,int> h,hs;for(auto&n:N_){int o=__builtin_popcount(n.x.o[S^1]),m=__builtin_popcount(n.x.o[S]);h[o+m]++;hs[o]++;}fprintf(stderr,"men:");for(auto&q:h)fprintf(stderr," %d:%d",q.first,q.second);fprintf(stderr,"\nopp:");for(auto&q:hs)fprintf(stderr," %d:%d",q.first,q.second);fprintf(stderr,"\n");}
 // extract
 if(stk.empty()&&rq.empty()){vector<char> s(N_.size());vector<int> q;for(size_t k=0;k<nr;k++){s[k]=1;q.push_back(k);}size_t h=0;while(h<q.size()){Node&n=N_[q[h++]];if(n.st!=1){puts("BAD");return 2;}if(n.m.s<0)continue;Pos y=mk(n.x,n.m);vector<Pos> R;int w;if(!replies(y,R,w)||w){puts("BAD2");return 2;}for(auto&c:R){int f=find(c);if(!s[f]){s[f]=1;q.push_back(f);}}}
  printf("SAFE set closed: %zu positions (of %zu visited), refuted %llu\n",q.size(),N_.size(),(long long)refd);if(a>6){ofstream o(v[6]);for(int i:q)o<<fen(N_[i].x)<<" "<<(int)N_[i].m.s<<" "<<(int)N_[i].m.d<<" "<<(int)N_[i].m.pr<<"\n";}}
}
