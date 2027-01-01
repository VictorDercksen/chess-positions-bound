// C12, search behind work/C12.md. Grade G5: a program, not a proof. No licence other than the repository's.
// All reachable positions with 31 men and all 16 pawns at home, found by going forward from the initial position,
// ply by ply: first the 32-man class of C10, then every capture out of it, then all moves inside the 12 rows
// (one row for each man that can be missing). For each row: the reached positions by castling rights, all valid
// placements, and how many unreached ones have no valid last move at all.
//   g++ -O3 -march=native -fopenmp -std=c++17 work/checks/c12.cpp -o /tmp/c12 && /tmp/c12     1 minute on 4 cores, 4 GB
//   /tmp/c12 40000 | python3 work/checks/rows.py sample     compares sampled positions with python-chess
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
#define B(s) (1ull<<(s))
static const u64 PAWNS=0xFFull<<8|0xFFull<<48;
u64 natt[64];
int sqi[64],sqs[48]; int pidx[64][64]; pair<int,int> plist[1128]; u64 patt[1128],pmask[1128];
struct Mv{int to;u64 need;int cas;int from,dst;}; // cas: 0 none, else king passes sq 'cas' (plus must not be in check)
struct Cfg{u64 occ;int k,q;u64 r;int rt;vector<Mv> mv,rev;}; // rt bit0 q-side, bit1 k-side
struct Side{vector<Cfg> c; map<array<u64,4>,int> id; int start; int nn;};
// col 0/1; missing: 0 none,1 N,2 Q,3 Bc,4 Bf,5 Ra,6 Rh
Side mk(int col,int miss){
  Side S; int h=col?56:0; u64 bis=(miss==3?0:B(h+2))|(miss==4?0:B(h+5)); S.nn=miss==1?1:2;
  vector<int> todo;
  auto get=[&](int k,int q,u64 r,int rt){array<u64,4>key={(u64)k,(u64)(q+1),r,(u64)rt};auto it=S.id.find(key);if(it!=S.id.end())return it->second;
    int i=S.c.size();S.id[key]=i;Cfg c;c.k=k;c.q=q;c.r=r;c.rt=rt;c.occ=B(k)|(q>=0?B(q):0)|r|bis;S.c.push_back(c);todo.push_back(i);return i;};
  // entry configurations: rooks may have moved before the capture, so seed all rook toggles with their rights
  auto seedall=[&](){ for(int a=0;a<3;a++)for(int b=0;b<3;b++){u64 r=0;int rt=0; if(miss!=5){r|=B(h+(a==1?1:0));if(a==2)rt|=1;} else if(a)continue;
      if(miss!=6){r|=B(h+(b==1?6:7));if(b==2)rt|=2;} else if(b)continue; get(h+4,miss==2?-1:h+3,r,rt);} };
  seedall();
  for(size_t z=0;z<todo.size();z++){int i=todo[z];Cfg c=S.c[i];
    auto slide=[&](int s,int lim,function<void(int,u64)> f){for(int d=-1;d<=1;d+=2){u64 need=0;for(int t=s+d,n=0;t>=h&&t<h+8&&n<lim;t+=d,n++){if(c.occ&B(t))break;need|=B(t);f(t,need);}}};
    vector<Mv> m;
    auto rts=[&](int s,int t){int r=c.rt;if(s==h+4||t==h+4)r=0;if(s==h||t==h)r&=~1;if(s==h+7||t==h+7)r&=~2;return r;};
    slide(c.k,1,[&](int t,u64 n){m.push_back({get(t,c.q,c.r,rts(c.k,t)),n,0,c.k,t});});
    if(c.q>=0)slide(c.q,8,[&](int t,u64 n){m.push_back({get(c.k,t,c.r,rts(c.q,t)),n,0,c.q,t});});
    for(u64 x=c.r;x;x&=x-1){int s=__builtin_ctzll(x);slide(s,8,[&](int t,u64 n){m.push_back({get(c.k,c.q,(c.r&~B(s))|B(t),rts(s,t)),n,0,s,t});});}
    if(c.rt&2&& !(c.occ&(B(h+5)|B(h+6))))m.push_back({get(h+6,c.q,(c.r&~B(h+7))|B(h+5),0),B(h+5)|B(h+6),h+5,h+4,h+6});
    if(c.rt&1&& !(c.occ&(B(h+1)|B(h+2)|B(h+3))))m.push_back({get(h+2,c.q,(c.r&~B(h))|B(h+3),0),B(h+1)|B(h+2)|B(h+3),h+3,h+4,h+2});
    S.c[i].mv=m;}
  for(size_t i=0;i<S.c.size();i++)for(auto&m:S.c[i].mv){Mv r=m;r.to=i;S.c[m.to].rev.push_back(r);}
  S.start=S.id.at({(u64)h+4,(u64)(miss==2?0:h+4),(miss==5?0:B(h))|(miss==6?0:B(h+7)),(u64)((miss==5?0:1)|(miss==6?0:2))});
  return S;}
struct Row{Side s[2];int np[2];u64 size;vector<u64> seen;vector<u64> fr;
  void init(int a,int b){s[0]=mk(0,a);s[1]=mk(1,b);for(int i=0;i<2;i++)np[i]=s[i].nn==2?1128:48;size=2ull*s[0].c.size()*s[1].c.size()*np[0]*np[1];seen.assign(size/64+1,0);}
  u64 enc(int t,int w,int b,int i,int j)const{return ((((u64)t*s[0].c.size()+w)*s[1].c.size()+b)*np[0]+i)*np[1]+j;}
  void dec(u64 x,int&t,int&w,int&b,int&i,int&j)const{j=x%np[1];x/=np[1];i=x%np[0];x/=np[0];b=x%s[1].c.size();x/=s[1].c.size();w=x%s[0].c.size();t=x/s[0].c.size();}
  u64 nm(int c,int i)const{return s[c].nn==2?pmask[i]:B(sqs[i]);} u64 na(int c,int i)const{return s[c].nn==2?patt[i]:natt[sqs[i]];}
};
u64 occ(const Row&R,int w,int b,int i,int j){return PAWNS|R.s[0].c[w].occ|R.s[1].c[b].occ|R.nm(0,i)|R.nm(1,j);}
int rep(const Row&R,int c,int i,int from,int to){if(R.s[c].nn==1)return sqi[to];int o=plist[i].first==from?plist[i].second:plist[i].first;return pidx[o][to];}
// forward moves that stay in the row; f(next index)
template<class F> void moves(const Row&R,u64 x,F f){int t,w,b,i,j;R.dec(x,t,w,b,i,j);int cf[2]={w,b},n[2]={i,j};u64 o=occ(R,w,b,i,j);
  int u=1-t;const Cfg&C=R.s[t].c[cf[t]];u64 ea=R.na(u,n[u]); // squares attacked by enemy knights
  bool safe=!(ea>>C.k&1);
  auto go=[&](int nc,int nn){return t?R.enc(0,w,nc,i,nn):R.enc(1,nc,b,nn,j);};
  if(safe)for(u64 m=R.nm(t,n[t]);m;m&=m-1){int s=__builtin_ctzll(m);for(u64 d=natt[s]&~o;d;d&=d-1)f(go(cf[t],rep(R,t,n[t],s,__builtin_ctzll(d))));}
  for(auto&m:C.mv){if(m.need&o)continue;if(ea>>R.s[t].c[m.to].k&1)continue;if(m.cas&&(!safe||(ea>>m.cas&1)))continue;f(go(m.to,n[t]));}}

string fen(const Row&R,u64 x){int t,w,b,i,j;R.dec(x,t,w,b,i,j);string g(64,'.');for(int c=0;c<2;c++){const Cfg&C=R.s[c].c[c?b:w];auto put=[&](u64 m,char ch){for(;m;m&=m-1)g[__builtin_ctzll(m)]=c?tolower(ch):ch;};
    put(C.occ,'B');put(C.r,'R');if(C.q>=0)put(B(C.q),'Q');put(B(C.k),'K');put(R.nm(c,c?j:i),'N');put(c?0xFFull<<48:0xFFull<<8,'P');}
  string s;for(int r=7;r>=0;r--){int e=0;for(int f=0;f<8;f++){char ch=g[8*r+f];if(ch=='.')e++;else{if(e)s+=char('0'+e);e=0;s+=ch;}}if(e)s+=char('0'+e);if(r)s+='/';}
  s+=t?" b ":" w ";int a=R.s[0].c[w].rt,z=R.s[1].c[b].rt;string c;if(a&2)c+='K';if(a&1)c+='Q';if(z&2)c+='k';if(z&1)c+='q';return s+(c.empty()?"-":c);}

// with a second argument: print about one reached position in `every`, with all positions one move on inside the row
void sample(const Row&Q,u64 every){for(u64 v=0;v<Q.seen.size();v++)for(u64 m=Q.seen[v];m;m&=m-1){u64 x=v*64+__builtin_ctzll(m);if((x*0x9E3779B97F4A7C15ull>>20)%every)continue;
    string o=fen(Q,x);moves(Q,x,[&](u64 y){o+="|"+fen(Q,y);});
    #pragma omp critical
    puts(("S "+o).c_str());}}
bool valid(const Row&R,u64 x){int t,w,b,i,j;R.dec(x,t,w,b,i,j);
  const Cfg&W=R.s[0].c[w],&K=R.s[1].c[b];if((W.occ|K.occ)&(R.nm(0,i)|R.nm(1,j)))return false;if(R.nm(0,i)&R.nm(1,j))return false;
  return t?!(R.na(1,j)>>W.k&1):!(R.na(0,i)>>K.k&1);}
// some valid predecessor inside the row (no reachability asked); g(pred) returns true to stop
template<class F> bool preds(const Row&R,u64 x,F g){int t,w,b,i,j;R.dec(x,t,w,b,i,j);int v=1-t;int cf[2]={w,b},n[2]={i,j};u64 o=occ(R,w,b,i,j);
  auto go=[&](int nc,int nn){return v?R.enc(1,w,nc,i,nn):R.enc(0,nc,b,nn,j);};
  for(u64 m=R.nm(v,n[v]);m;m&=m-1){int s=__builtin_ctzll(m);for(u64 d=natt[s]&~o;d;d&=d-1){u64 p=go(cf[v],rep(R,v,n[v],s,__builtin_ctzll(d)));if(valid(R,p)&&g(p))return true;}}
  for(auto&m:R.s[v].c[cf[v]].rev){const Cfg&P=R.s[v].c[m.to];u64 oo=(o&~R.s[v].c[cf[v]].occ)|P.occ;if((m.need&oo)||(P.occ&(R.nm(0,i)|R.nm(1,j))))continue;
    u64 ea=R.na(t,n[t]);if(m.cas&&((ea>>P.k&1)||(ea>>m.cas&1)))continue;u64 p=go(m.to,n[v]);if(valid(R,p)&&g(p))return true;}
  return false;}
int main(int ac,char**av){u64 every=ac>1?atoll(av[1]):0;
  for(int s=0;s<64;s++){natt[s]=0;for(int t=0;t<64;t++)if(abs(s%8-t%8)*abs(s/8-t/8)==2)natt[s]|=B(t);}
  int n=0;for(int s=0;s<64;s++){sqi[s]=-1;if(!(PAWNS&B(s))){sqi[s]=n;sqs[n++]=s;}}
  n=0;memset(pidx,-1,sizeof pidx);for(int a=0;a<64;a++)for(int b=a+1;b<64;b++)if(sqi[a]>=0&&sqi[b]>=0){pidx[a][b]=pidx[b][a]=n;plist[n]={a,b};pmask[n]=B(a)|B(b);patt[n]=natt[a]|natt[b];n++;}
  Row D;D.init(0,0);
  const char*nm[13]={"","no white N","no white Q","no white Bc1","no white Bf1","no white Ra1","no white Rh1","no black N","no black Q","no black Bc8","no black Bf8","no black Ra8","no black Rh8"};
  vector<Row> R(13);for(int m=1;m<=6;m++){R[m].init(m,0);R[m+6].init(0,m);}
  for(int m=1;m<=12;m++)fprintf(stderr,"%s: configs %zu x %zu\n",nm[m],R[m].s[0].c.size(),R[m].s[1].c.size());
  u64 st=D.enc(0,D.s[0].start,D.s[1].start,pidx[1][6],pidx[57][62]);D.seen[st/64]|=1ull<<(st%64);D.fr={st};
  vector<vector<vector<u64>>> seeds(13); // seeds[m][ply]
  u64 dt=1;int ply=0;vector<u64> lv32={1};
  auto cfgid=[&](Side&S,int k,int q,u64 r,int rt){return S.id.at({(u64)k,(u64)(q+1),r,(u64)rt});};
  while(!D.fr.empty()){vector<u64> nx;for(int m=1;m<13;m++)seeds[m].push_back({});
    for(u64 x:D.fr){
      moves(D,x,[&](u64 y){if(!(D.seen[y/64]>>(y%64)&1)){D.seen[y/64]|=1ull<<(y%64);nx.push_back(y);}});
      // captures of a man that is not a pawn
      int t,w,b,i,j;D.dec(x,t,w,b,i,j);int cf[2]={w,b},nn[2]={i,j};int u=1-t;const Cfg&C=D.s[t].c[cf[t]],&E=D.s[u].c[cf[u]];int eh=u?56:0;
      u64 en=D.nm(u,nn[u]),ea=D.na(u,nn[u]),bis=B(eh+2)|B(eh+5);
      auto cap=[&](int y,int nc,int mynn,bool mine){ // enemy man on y removed; mover has config nc (id in D) and knights mynn
        int row,ec=-1,enn=nn[u];
        if(en&B(y)){int o=plist[nn[u]].first==y?plist[nn[u]].second:plist[nn[u]].first;if(natt[o]>>D.s[t].c[nc].k&1)return;row=1;enn=sqi[o];
          ec=cfgid(R[u?7:1].s[u],E.k,E.q,E.r,E.rt);}
        else {if(ea>>D.s[t].c[nc].k&1)return; if(y==E.k){fprintf(stderr,"king capture?!\n");exit(1);}
          if(y==E.q){row=2;ec=cfgid(R[row+6*u].s[u],E.k,-1,E.r,E.rt);}
          else if(y==eh+2||y==eh+5){row=y==eh+2?3:4;ec=cfgid(R[row+6*u].s[u],E.k,E.q,E.r,E.rt);}
          else {int a=(y&7)<4;row=a?5:6;ec=cfgid(R[row+6*u].s[u],E.k,E.q,E.r&~B(y),E.rt&~(a?1:2));}}
        Row&Q=R[row+6*u];const Cfg&N=D.s[t].c[nc];int mc=cfgid(Q.s[t],N.k,N.q,N.r,N.rt);
        u64 z=t?Q.enc(0,ec,mc,enn,mynn):Q.enc(1,mc,ec,mynn,enn);seeds[row+6*u][ply].push_back(z);};
      u64 tg=(E.occ|en)&~B(E.k);
      for(u64 m=D.nm(t,nn[t]);m;m&=m-1){int s=__builtin_ctzll(m);for(u64 d=natt[s]&tg;d;d&=d-1){int y=__builtin_ctzll(d);cap(y,cf[t],rep(D,t,nn[t],s,y),true);}}
      for(u64 r=C.r;r;r&=r-1){int s=__builtin_ctzll(r);int h=t?56:0;for(int d=-1;d<=1;d+=2){int y=s+d;if(y<h||y>=h+8)continue;u64 own=C.occ|D.nm(t,nn[t]);if(own&B(y))continue;if(!(en&B(y)))continue;
          int rt=C.rt;if(s==h)rt&=~1;if(s==h+7)rt&=~2;cap(y,cfgid(D.s[t],C.k,C.q,(C.r&~B(s))|B(y),rt),nn[t],true);}}
      // queen, bishops, king of the 32-man class: neighbours on their own rank c..f are own men, never a capture
    }
    for(int m=1;m<13;m++){auto&v=seeds[m][ply];sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
    D.fr.swap(nx);ply++;dt+=D.fr.size();if(D.fr.size())lv32.push_back(D.fr.size());}
  printf("32 men: %llu reached, %d plies\n",(unsigned long long)dt,ply-1);
  printf("32 men by ply:");for(u64 v:lv32)printf(" %llu",(unsigned long long)v);puts("");
  vector<u64> lvl(400,0);u64 total=0;
  vector<u64> res(13*5);
  #pragma omp parallel for schedule(dynamic,1) num_threads(4)
  for(int m=1;m<13;m++){Row&Q=R[m];u64 cnt=0;vector<u64> my(400,0);size_t ns=0;
    auto sd=seeds[m];vector<u64> allseeds;
    for(int d=0;;d++){ // Q.fr = new at ply d; build ply d+1
      vector<u64> nx;auto add=[&](u64 y){if(!(Q.seen[y/64]>>(y%64)&1)){Q.seen[y/64]|=1ull<<(y%64);nx.push_back(y);}};
      for(u64 x:Q.fr)moves(Q,x,add);
      if(d<(int)sd.size()){for(u64 y:sd[d]){add(y);}ns+=sd[d].size();}
      Q.fr.swap(nx);cnt+=Q.fr.size();my[d+1]+=Q.fr.size();
      if(Q.fr.empty()&&d>=(int)sd.size())break;}
    for(auto&v:sd)for(u64 y:v)allseeds.push_back(y);sort(allseeds.begin(),allseeds.end());allseeds.erase(unique(allseeds.begin(),allseeds.end()),allseeds.end());
    u64 V=0,nolast=0,other=0,badv=0;map<int,u64> byr;map<int,u64> oth;u64 rp[32]={0};string ex;int sh=0;u64 oddt[2]={0,0};
    for(u64 x=0;x<Q.size;x++){bool r=Q.seen[x/64]>>(x%64)&1;if(!valid(Q,x)){if(r)badv++;continue;}V++;
      if(r){int t,w,b,i,j;Q.dec(x,t,w,b,i,j);u64 o=occ(Q,w,b,i,j);byr[Q.s[0].c[w].rt|Q.s[1].c[b].rt<<2]++;rp[(Q.s[0].c[w].rt|Q.s[1].c[b].rt<<2)*2+((__builtin_popcountll(o&0xAA55AA55AA55AA55ull)+t)&1)]++;oddt[(__builtin_popcountll(o&0xAA55AA55AA55AA55ull)+t)&1]++;continue;}
      bool p=preds(Q,x,[&](u64){return true;});if(p){other++;{int t,w,b,i,j;Q.dec(x,t,w,b,i,j);u64 o=occ(Q,w,b,i,j);oth[(Q.s[0].c[w].rt|Q.s[1].c[b].rt<<2)*2+((__builtin_popcountll(o&0xAA55AA55AA55AA55ull)+t)&1)]++;}if(sh++<3){int t,w,b,i,j;Q.dec(x,t,w,b,i,j);char bf[200];sprintf(bf,"   e.g. turn %d W(k%d q%d r%llx rt%d) B(k%d q%d r%llx rt%d) n %llx %llx\n",t,Q.s[0].c[w].k,Q.s[0].c[w].q,(unsigned long long)Q.s[0].c[w].r,Q.s[0].c[w].rt,Q.s[1].c[b].k,Q.s[1].c[b].q,(unsigned long long)Q.s[1].c[b].r>>56,Q.s[1].c[b].rt,(unsigned long long)Q.nm(0,i),(unsigned long long)Q.nm(1,j));ex+=bf;}}else nolast++;}
    #pragma omp critical
    {printf("%-13s reached %10llu  entries %9zu  valid %10llu  unreached: no last move %9llu, other %9llu  parity split %llu/%llu invalid-reached %llu\n",nm[m],(unsigned long long)cnt,allseeds.size(),(unsigned long long)V,(unsigned long long)nolast,(unsigned long long)other,(unsigned long long)oddt[0],(unsigned long long)oddt[1],(unsigned long long)badv);
     printf("   by rights (bit a1 h1 a8 h8):");for(auto&p:byr)printf(" %d:%llu",p.first,(unsigned long long)p.second);printf("\n   reached by rights, one parity only:");for(int z=0;z<16;z++)if(rp[2*z]+rp[2*z+1]&&(!rp[2*z]||!rp[2*z+1]))printf(" %d",z);printf("\n   other, by rights and parity:");for(auto&p:oth)printf(" %d/%d:%llu",p.first/2,p.first%2,(unsigned long long)p.second);puts("");fputs(ex.c_str(),stdout);fflush(stdout);
     for(int d=0;d<400;d++)lvl[d]+=my[d];total+=cnt;}
    if(every)sample(Q,every);
    vector<u64>().swap(Q.seen);}
  printf("TOTAL 31 men, all pawns home: %llu\n31 men by ply:",(unsigned long long)total);int last=399;while(!lvl[last])last--;for(int d=0;d<=last;d++)printf(" %llu",(unsigned long long)lvl[d]);puts("");
}
