// C13, search behind work/C13.md. Grade G5: a program, not a proof.
// All reachable positions with 32 men in which exactly one pawn, a rook pawn, has left its home square.
// Goes through the squares of that pawn in order. Each row starts from every pawn step out of the earlier rows.
//   g++ -O3 -march=native -fopenmp -std=c++17 work/checks/c13.cpp -o /tmp/c13
//   /tmp/c13 COLOUR WING 0 0 1      COLOUR 0 White, 1 Black. WING 0 a-file, 1 h-file. One step only: seconds, 1 GB
//   /tmp/c13 COLOUR WING            all four squares: 3 minutes on 4 cores, 2 GB
//   /tmp/c13 COLOUR WING 7          new positions ply by ply, for rows.py ply 7
//   /tmp/c13 COLOUR WING 0 20000 1 | python3 work/checks/rows.py sample
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;
#define NP 1176
#define B(s) (1ull<<(s))
static u64 PAWNS=0xFFull<<8|0xFFull<<48;
u64 natt[64];
int sqi[64],sqs[64]; int pidx[64][64]; pair<int,int> plist[NP]; u64 patt[NP],pmask[NP];
struct Mv{int to;u64 need;int cas;int from,dst;}; // cas: 0 none, else king passes sq 'cas' (plus must not be in check)
struct Cfg{u64 occ;int k,q;u64 r;int rt;vector<Mv> mv,rev;}; // rt bit0 q-side, bit1 k-side
struct Side{vector<Cfg> c; map<array<u64,4>,int> id; int start; int nn;};

// wing: -1 none moved on this side; 0/1 = own a/h pawn has moved, so that rook slides freely. walls = all pawns
Side mk(int col,int wing,u64 pawns){
  Side S;int h=col?56:0;S.nn=2;u64 fz=B(h+2)|B(h+3)|B(h+4)|B(h+5);u64 wall=pawns|fz|B((56-h)+2)|B((56-h)+3)|B((56-h)+4)|B((56-h)+5);
  vector<int> todo;auto get=[&](u64 r,int rt){array<u64,4>key={(u64)h+4,(u64)h+4,r,(u64)rt};auto it=S.id.find(key);if(it!=S.id.end())return it->second;
    int i=S.c.size();S.id[key]=i;Cfg c;c.k=h+4;c.q=h+3;c.r=r;c.rt=rt;c.occ=fz|r;S.c.push_back(c);todo.push_back(i);return i;};
  for(int a=0;a<3;a++)for(int b=0;b<3;b++){get(B(h+(a==1?1:0))|B(h+(b==1?6:7)),(a==2?1:0)|(b==2?2:0));}
  const int dx[4]={1,-1,0,0},dy[4]={0,0,1,-1};
  for(size_t z=0;z<todo.size();z++){int i=todo[z];Cfg c=S.c[i];vector<Mv> m;
    for(u64 x=c.r;x;x&=x-1){int s=__builtin_ctzll(x);for(int d=0;d<4;d++){u64 need=0;int X=s%8+dx[d],Y=s/8+dy[d];for(;X>=0&&X<8&&Y>=0&&Y<8;X+=dx[d],Y+=dy[d]){int t=Y*8+X;if((wall|c.occ)&B(t))break;need|=B(t);
      int r=c.rt;if(s==h)r&=~1;if(s==h+7)r&=~2;m.push_back({get((c.r&~B(s))|B(t),r),need,0,s,t});}}}
    S.c[i].mv=m;}
  for(size_t i=0;i<S.c.size();i++)for(auto&m:S.c[i].mv){Mv r=m;r.to=i;S.c[m.to].rev.push_back(r);}
  S.start=S.id.at({(u64)h+4,(u64)h+4,B(h)|B(h+7),3ull});return S;}
int mover;
struct Row{Side s[2];int np[2];u64 size;vector<u64> seen;vector<u64> fr;
  u64 P;void init(int a,int b,u64 pw){P=pw;s[0]=mk(0,a,pw);s[1]=mk(1,b,pw);for(int i=0;i<2;i++)np[i]=NP;size=2ull*s[0].c.size()*s[1].c.size()*np[0]*np[1];seen.assign(size/64+1,0);}
  u64 enc(int t,int w,int b,int i,int j)const{return ((((u64)t*s[0].c.size()+w)*s[1].c.size()+b)*np[0]+i)*np[1]+j;}
  void dec(u64 x,int&t,int&w,int&b,int&i,int&j)const{j=x%np[1];x/=np[1];i=x%np[0];x/=np[0];b=x%s[1].c.size();x/=s[1].c.size();w=x%s[0].c.size();t=x/s[0].c.size();}
  u64 nm(int c,int i)const{return s[c].nn==2?pmask[i]:B(sqs[i]);} u64 na(int c,int i)const{return s[c].nn==2?patt[i]:natt[sqs[i]];}
};
u64 occ(const Row&R,int w,int b,int i,int j){return R.P|R.s[0].c[w].occ|R.s[1].c[b].occ|R.nm(0,i)|R.nm(1,j);}
int rep(const Row&R,int c,int i,int from,int to){if(R.s[c].nn==1)return sqi[to];int o=plist[i].first==from?plist[i].second:plist[i].first;return pidx[o][to];}
// forward moves that stay in the row; f(next index)
template<class F> void moves(const Row&R,u64 x,F f){int t,w,b,i,j;R.dec(x,t,w,b,i,j);int cf[2]={w,b},n[2]={i,j};u64 o=occ(R,w,b,i,j);
  int u=1-t;const Cfg&C=R.s[t].c[cf[t]];u64 ea=R.na(u,n[u]); // squares attacked by enemy knights
  bool safe=!(ea>>C.k&1);
  auto go=[&](int nc,int nn){return t?R.enc(0,w,nc,i,nn):R.enc(1,nc,b,nn,j);};
  if(safe)for(u64 m=R.nm(t,n[t]);m;m&=m-1){int s=__builtin_ctzll(m);for(u64 d=natt[s]&~o;d;d&=d-1)f(go(cf[t],rep(R,t,n[t],s,__builtin_ctzll(d))));}
  for(auto&m:C.mv){if(m.need&o)continue;if(ea>>R.s[t].c[m.to].k&1)continue;if(m.cas&&(!safe||(ea>>m.cas&1)))continue;f(go(m.to,n[t]));}}

string fen(const Row&R,u64 x){int t,w,b,i,j;R.dec(x,t,w,b,i,j);string g(64,'.');for(int c=0;c<2;c++){const Cfg&C=R.s[c].c[c?b:w];auto put=[&](u64 m,char ch){for(;m;m&=m-1)g[__builtin_ctzll(m)]=c?tolower(ch):ch;};
    put(C.occ,'B');put(C.r,'R');if(C.q>=0)put(B(C.q),'Q');put(B(C.k),'K');put(R.nm(c,c?j:i),'N');put(c?R.P&(0xFFull<<48|(mover?~(0xFFull<<8):0)):R.P&(0xFFull<<8|(mover?0:~(0xFFull<<48))),'P');}
  string s;for(int r=7;r>=0;r--){int e=0;for(int f=0;f<8;f++){char ch=g[8*r+f];if(ch=='.')e++;else{if(e)s+=char('0'+e);e=0;s+=ch;}}if(e)s+=char('0'+e);if(r)s+='/';}
  s+=t?" b ":" w ";int a=R.s[0].c[w].rt,z=R.s[1].c[b].rt;string c;if(a&2)c+='K';if(a&1)c+='Q';if(z&2)c+='k';if(z&1)c+='q';return s+(c.empty()?"-":c);}

// with a second argument: print about one reached position in `every`, with all positions one move on inside the row
void sample(const Row&Q,u64 every){for(u64 v=0;v<Q.seen.size();v++)for(u64 m=Q.seen[v];m;m&=m-1){u64 x=v*64+__builtin_ctzll(m);if((x*0x9E3779B97F4A7C15ull>>20)%every)continue;
    string o=fen(Q,x);moves(Q,x,[&](u64 y){o+="|"+fen(Q,y);});
    #pragma omp critical
    puts(("S "+o).c_str());}}
bool valid(const Row&R,u64 x){int t,w,b,i,j;R.dec(x,t,w,b,i,j);
  const Cfg&W=R.s[0].c[w],&K=R.s[1].c[b];if((W.occ|K.occ)&(R.nm(0,i)|R.nm(1,j)))return false;if(R.nm(0,i)&R.nm(1,j))return false;if(R.P&(R.nm(0,i)|R.nm(1,j)))return false;
  return t?!(R.na(1,j)>>W.k&1):!(R.na(0,i)>>K.k&1);}
// some valid predecessor inside the row (no reachability asked); g(pred) returns true to stop
template<class F> bool preds(const Row&R,u64 x,F g){int t,w,b,i,j;R.dec(x,t,w,b,i,j);int v=1-t;int cf[2]={w,b},n[2]={i,j};u64 o=occ(R,w,b,i,j);
  auto go=[&](int nc,int nn){return v?R.enc(1,w,nc,i,nn):R.enc(0,nc,b,nn,j);};
  for(u64 m=R.nm(v,n[v]);m;m&=m-1){int s=__builtin_ctzll(m);for(u64 d=natt[s]&~o;d;d&=d-1){u64 p=go(cf[v],rep(R,v,n[v],s,__builtin_ctzll(d)));if(valid(R,p)&&g(p))return true;}}
  for(auto&m:R.s[v].c[cf[v]].rev){const Cfg&P=R.s[v].c[m.to];u64 oo=(o&~R.s[v].c[cf[v]].occ)|P.occ;if((m.need&oo)||(P.occ&(R.nm(0,i)|R.nm(1,j))))continue;
    u64 ea=R.na(t,n[t]);if(m.cas&&((ea>>P.k&1)||(ea>>m.cas&1)))continue;u64 p=go(m.to,n[v]);if(valid(R,p)&&g(p))return true;}
  return false;}

int main(int ac,char**av){
  int pc=atoi(av[1]),wg=atoi(av[2]),maxply=ac>3?atoi(av[3]):0;u64 every=ac>4?atoll(av[4]):0;int upto=ac>5?atoi(av[5]):4;mover=pc; // colour and wing of the pawn that moved
  for(int s=0;s<64;s++){natt[s]=0;for(int t=0;t<64;t++)if(abs(s%8-t%8)*abs(s/8-t/8)==2)natt[s]|=B(t);}
  // knights may also stand on the vacated pawn square
  int hp=(pc?48:8)+(wg?7:0);int f=pc?-8:8;u64 FP=(0xFFull<<8|0xFFull<<48)&~B(hp);
  int n=0;for(int s=0;s<64;s++){sqi[s]=-1;if(!(FP&B(s)))sqi[s]=n++;}
  n=0;for(int a=0;a<64;a++)for(int b=a+1;b<64;b++)if(sqi[a]>=0&&sqi[b]>=0){pidx[a][b]=pidx[b][a]=n;plist[n]={a,b};pmask[n]=B(a)|B(b);patt[n]=natt[a]|natt[b];n++;}
  if(n!=NP){fprintf(stderr,"%d pairs\n",n);return 1;}
  vector<Row> R(5);int pos[5];for(int k=0;k<5;k++){pos[k]=hp+k*f;u64 pw=FP|B(pos[k]);int w=k?wg:-1;R[k].init(pc?-1:w,pc?w:-1,pw);if(maxply==0&&k>1)vector<u64>().swap(R[k].seen);}
  auto push=[&](int a,int b,u64 x,u64&y){const Row&P=R[a],&Q=R[b];int t,w,c,i,j;P.dec(x,t,w,c,i,j);if(t!=pc)return false;u64 o=occ(P,w,c,i,j);
    for(int k=a+1;k<=b;k++)if(o&B(pos[k]))return false;int u=1-t;const Cfg&C=P.s[t].c[t?c:w];if(P.na(u,t?i:j)>>C.k&1)return false;
    auto tr=[&](int s,int g){const Cfg&G=P.s[s].c[g];return Q.s[s].id.at({(u64)G.k,(u64)G.q+1,G.r,(u64)G.rt});};
    y=Q.enc(1-t,tr(0,w),tr(1,c),i,j);return true;};
  if(maxply){ vector<vector<u64>> fr(5);u64 st=R[0].enc(0,R[0].s[0].start,R[0].s[1].start,pidx[1][6],pidx[57][62]);fr[0]={st};R[0].seen[st/64]|=1ull<<(st%64);
    for(int d=1;d<=maxply;d++){vector<vector<u64>> nx(5);auto add=[&](int k,u64 y){auto&S=R[k].seen;if(!(S[y/64]>>(y%64)&1)){S[y/64]|=1ull<<(y%64);nx[k].push_back(y);}};
      for(int k=0;k<5;k++)for(u64 x:fr[k]){moves(R[k],x,[&](u64 y){add(k,y);});u64 y;if(k<4&&push(k,k+1,x,y))add(k+1,y);if(k==0&&push(0,2,x,y))add(2,y);}
      fr=nx;printf("%d",d);for(int k=0;k<5;k++)printf(" %zu",fr[k].size());puts("");fflush(stdout);}
    return 0;}
  for(int k=0;k<=upto;k++){Row&Q=R[k];if(k>1)Q.seen.assign(Q.size/64+1,0);auto at=[&](u64 y){u64 b=1ull<<(y%64);if(!(__atomic_load_n(&Q.seen[y/64],__ATOMIC_RELAXED)&b))__atomic_fetch_or(&Q.seen[y/64],b,__ATOMIC_RELAXED);};
    u64 W=Q.size/64+1;
    auto from=[&](int a){const Row&P=R[a];
      #pragma omp parallel for schedule(dynamic,4096)
      for(u64 v=0;v<P.seen.size();v++)for(u64 m=P.seen[v];m;m&=m-1){u64 y;if(push(a,k,v*64+__builtin_ctzll(m),y))at(y);}};
    if(k==0)at(Q.enc(0,Q.s[0].start,Q.s[1].start,pidx[1][6],pidx[57][62]));else from(k-1);if(k==2)from(0);
    vector<u64> done(W,0);int it=0;
    for(bool ch=true;ch;it++){ch=false;
      #pragma omp parallel for schedule(dynamic,4096) reduction(|:ch)
      for(u64 v=0;v<W;v++)for(;;){u64 m=__atomic_load_n(&Q.seen[v],__ATOMIC_RELAXED)&~done[v];if(!m)break;done[v]|=m;ch=true;for(;m;m&=m-1)moves(Q,v*64+__builtin_ctzll(m),at);}}
    vector<u64>().swap(done);
    u64 cnt=0,V=0,nl=0,ot=0,bad=0,p0=0,p1=0,otp[2]={0,0};array<u64,16> br{};string ex;int sh=0;
    #pragma omp parallel
    {array<u64,16> b2{};
    #pragma omp for schedule(dynamic,4096) reduction(+:cnt,V,nl,ot,bad,p0,p1,otp[:2])
    for(u64 v=0;v<W;v++)for(int q=0;q<64;q++){u64 x=v*64+q;if(x>=Q.size)break;bool r=Q.seen[v]>>q&1;if(!valid(Q,x)){bad+=r;continue;}V++;int t,w,b,i,j;Q.dec(x,t,w,b,i,j);u64 o=occ(Q,w,b,i,j);int pr=(__builtin_popcountll(o&0xAA55AA55AA55AA55ull)+t)&1;
      if(r){cnt++;(pr?p1:p0)++;b2[Q.s[0].c[w].rt|Q.s[1].c[b].rt<<2]++;continue;}
      bool p=preds(Q,x,[&](u64){return true;});
      if(!p&&k&&t!=pc){ // a pawn step was the last move
        u64 ow=Q.na(pc,pc?j:i);bool s0=!(ow>>Q.s[1-pc].c[pc?w:b].k&1);const Cfg&A=Q.s[pc].c[pc?b:w];
        if(s0&&!(o&B(pos[k-1]))&&R[k-1].s[pc].id.count({(u64)A.k,(u64)A.q+1,A.r,(u64)A.rt}))p=true;
        if(k==2&&s0&&!(o&B(pos[1]))&&!(o&B(pos[0]))&&R[0].s[pc].id.count({(u64)A.k,(u64)A.q+1,A.r,(u64)A.rt}))p=true;}
      if(p){ot++;otp[pr]++;
        #pragma omp critical
        if(sh++<4){char bf[200];sprintf(bf,"   other: turn %d W r%llx rt%d B r%llx rt%d wn %llx bn %llx\n",t,(unsigned long long)Q.s[0].c[w].r,Q.s[0].c[w].rt,(unsigned long long)Q.s[1].c[b].r,Q.s[1].c[b].rt,(unsigned long long)Q.nm(0,i),(unsigned long long)Q.nm(1,j));ex+=bf;}}
      else nl++;}
    #pragma omp critical
    for(int z=0;z<16;z++)br[z]+=b2[z];}
    printf("pawn %c%d (%s): configs %zux%zu passes %d reached %llu valid %llu unreached: no last move %llu, other %llu (parity %llu/%llu) reached parity %llu/%llu invalid-reached %llu\n   rights:",'a'+pos[k]%8,pos[k]/8+1,k?(pc?"black":"white"):"home",Q.s[0].c.size(),Q.s[1].c.size(),it,(unsigned long long)cnt,(unsigned long long)V,(unsigned long long)nl,(unsigned long long)ot,(unsigned long long)otp[0],(unsigned long long)otp[1],(unsigned long long)p0,(unsigned long long)p1,(unsigned long long)bad);
    for(int z=0;z<16;z++)printf(" %llu",(unsigned long long)br[z]);puts("");fputs(ex.c_str(),stdout);fflush(stdout);
    if(every)sample(Q,every);
    if(k>1)vector<u64>().swap(R[k-1].seen);if(k==2)vector<u64>().swap(R[0].seen);}
}
