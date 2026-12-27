// how many regions are needed?  for one king pair: sample members (labels only through quietness+F), library of RL regions
#define main main_
#include "e2.cpp"
#undef main
static bool sampleAt(Pos&P,int ka,int kb){for(int&x:P.b)x=-1;u64 occ=0;int n=0;while(n<26){u64 r=rn();int s=r&63;if(s==ka||s==kb||occ>>s&1)continue;occ|=1ull<<s;P.b[s]=r>>6&7;n++;}P.occ=occ;P.k[0]=ka;P.k[1]=kb;
 for(int i=0;i<2;i++){for(int d=0;d<8;d++){int x=P.k[i]%8+dx8[d],y=P.k[i]/8+dy8[d];while(x>=0&&y>=0&&x<8&&y<8){int m=P.b[y*8+x];if(m>=0){if((m>>2)!=i&&((m&3)==0||(m&3)==(d<4?1:2)))return false;break;}x+=dx8[d];y+=dy8[d];}}for(u64 q=KNA[P.k[i]];q;q&=q-1)if(P.b[__builtin_ctzll(q)]==(i?3:7))return false;}
 int cn[2][5]={},nw=0;for(int s=0;s<64;s++)if(P.b[s]>=0){int m=P.b[s],q=m&3,co=m>>2;nw+=!co;cn[co][q==0?0:q==1?1:q==3?2:3+((s%8+s/8)&1)]++;}
 if(nw<11||nw>15)return false;for(int i=0;i<2;i++)if(!(cn[i][0]>=1&&cn[i][1]>=2&&cn[i][2]>=2&&cn[i][3]>=1&&cn[i][4]>=1))return false;return cn[0][3]+cn[1][3]<=4&&cn[0][4]+cn[1][4]<=4;}
int main(int c,char**v){for(auto&x:X)x=12345+(&x-X)*77;ini();load("gc6b.txt");int a=(v[1][1]-'1')*8+v[1][0]-'a',b=(v[2][1]-'1')*8+v[2][0]-'a';int N=atoi(v[3]);double TL=atof(v[4]);bool ns=c>5;
 struct L{u64 R;int A;long h;};vector<L> lib;long cov=0,n=0,tryd=0,succ=0,hit=0,cap=0;unordered_map<u64,int> fail;auto t0=clock();long bn=0,bh=0,bs=0;
 for(;n<N;){Pos P;if(!sampleAt(P,a,b))continue;n++;u64 G=0,O=0,K=1ull<<a|1ull<<b;for(int i=0;i<2;i++)for(int d=0;d<8;d++){int x=P.k[i]%8+dx8[d],y=P.k[i]/8+dy8[d];while(x>=0&&y>=0&&x<8&&y<8){u64 t=1ull<<(y*8+x);if(t&K)break;if(P.occ&t){G|=t;break;}O|=t;x+=dx8[d];y+=dy8[d];}}
  u64 M=~(K|G|O);if(!ns)M&=~(KNA[a]|KNA[b]);int f=26-pc(G);cap+=pc(M);bn++;bool h=false;for(auto&l:lib)if(!(l.R&~M)&&l.A>=f+1){h=true;l.h++;break;}
  if(h){hit++;bh++;}else{tryd++;RLres r=RL(M,min(f+2,24),false);if(r.ok&&r.amax>=f+1){succ++;bs++;u64 R=r.R;int A=r.amax;// shrink
      for(int s=0;s<64;s++)if(R>>s&1){u64 Q=R&~(1ull<<s);RLres q=RL(Q,f+1,false);if(q.ok&&q.amax>=f+1&&q.R==Q){R=Q;A=q.amax;}}
      lib.push_back({R,A,1});}}
  if(n%500==0){printf("n %ld: hit %.3f new %.3f (total good %.3f) lib %zu, mean |M| %.1f  %.0fs\n",n,bh/(double)bn,bs/(double)bn,(bh+bs)/(double)bn,lib.size(),cap/(double)n,(clock()-t0)/1e6);fflush(stdout);bn=bh=bs=0;}
  if((clock()-t0)/1e6>TL)break;}
 map<int,int>H;for(auto&l:lib)H[pc(l.R)]++;for(auto&h:H)printf(" |R|=%d:%d",h.first,h.second);puts("");}
