// T + bishop colour: promotions on light/dark promotion squares must cover the bishop excess of that colour.
#include "board.hpp"
typedef array<int8_t,8> V; // xw,cb,xb,cw used ; then missing promotions wL,wD,bL,bD (all: smaller is better)
static bool le(const V&a,const V&b){for(int i=0;i<8;i++)if(a[i]>b[i])return false;return true;}
static void add(vector<V>&v,const V&c){for(auto&x:v)if(le(x,c))return; v.erase(remove_if(v.begin(),v.end(),[&](const V&x){return le(c,x);}),v.end());v.push_back(c);}
bool feas(const Local&L,const int*word,Cost R,int F,const int*need){ map<array<int8_t,4>,vector<V>> cur,nx; V z{0,0,0,0,(int8_t)need[0],(int8_t)need[1],(int8_t)need[2],(int8_t)need[3]}; cur[{0,0,0,0}]={z}; int M=L.M;
 for(int f=0;f<8;f++){nx.clear(); int w=word[f],nw=0,nb=0; for(int u=w;u>1;u>>=1)(u&1?nw:nb)++;
  int iw=4+(f%2==1), ib=6+(f%2==0); // white: odd file index -> dark (index 5); black: even file index -> dark (index 7)
  for(auto&[e,cs]:cur){int Fw=f==7?0:min<int>(F,R.cw),Fb=f==7?0:min<int>(F,R.cb);
   for(int wr=0;wr<=Fw;wr++)for(int wl=0;wl+wr<=Fw;wl++)for(int br=0;br<=Fb;br++)for(int bl=0;bl+br<=Fb;bl++){
    int aw=e[0]+wl,dw=e[1]+wr,ab=e[2]+bl,db=e[3]+br;if(aw>M||dw>M||ab>M||db>M)continue; auto&lv=L.get(w,aw,dw,ab,db);
    for(auto&l:lv)for(auto&c:cs){V d=c;d[0]+=l.xw;d[1]+=l.cb;d[2]+=l.xb;d[3]+=l.cw;if(d[0]>R.xw||d[1]>R.cb||d[2]>R.xb||d[3]>R.cw)continue;
     int pw=1+aw-dw-l.xw-nw,pb=1+ab-db-l.xb-nb; d[iw]=max(0,d[iw]-pw);d[ib]=max(0,d[ib]-pb); add(nx[{(int8_t)wr,(int8_t)wl,(int8_t)br,(int8_t)bl}],d);}
   }}
  swap(cur,nx);if(cur.empty())return false;}
 for(auto&c:cur.begin()->second)if(!c[4]&&!c[5]&&!c[6]&&!c[7])return true; return false;}
int main(int argc,char**argv){int M=argc>1?atoi(argv[1]):6; Local L(M); map<array<int,16>,bool> memo; long unk=0;auto t0=clock();
 string b,t,c,e;Pos q;while(cin>>b>>t>>c>>e){parse(b,t,q); if(!invOK(q)){puts("0");continue;}
  array<int,16> k;for(int i=0;i<8;i++)k[i]=q.word[i];k[8]=q.m[0];k[9]=q.d[0];k[10]=q.m[1];k[11]=q.d[1];int need[4]={q.exL[0],q.exD[0],q.exL[1],q.exD[1]};for(int i=0;i<4;i++)k[12+i]=need[i];
  auto it=memo.find(k);bool r;if(it!=memo.end())r=it->second;else{int cb=q.d[0]+q.m[0],cw=q.d[1]+q.m[1];Cost R{(int8_t)q.m[0],(int8_t)min(cb,M),(int8_t)q.m[1],(int8_t)min(cw,M)}; int mx=max(cb,cw);
   r=false;for(int F=1;F<=M&&!r;F++){r=feas(L,q.word,R,F,need);if(F>=mx)break;} if(!r&&mx>M){r=true;unk++;} memo[k]=r;}
  puts(r?"1":"0");}
 fprintf(stderr,"classes %zu unknown %ld time %.1f\n",memo.size(),unk,(clock()-t0)/1e6);}
