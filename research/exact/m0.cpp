// 8x8: all reachable positions with 32 men and all 16 pawns at home. State: 4 rook slots, 4 knights (2W,2B unordered), rights, turn.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
// board of 64 chars; generic naive generator restricted to moves that keep the set (N moves, R slides; all others are provably absent)
struct St{ unsigned char wn[2],bn[2]; unsigned char r[4]; unsigned char rights,turn;};
int main(){
  // blocked squares: pawns ranks 2,7; c,d,e,f on ranks 1,8
  u64 fixedm=0;for(int f=0;f<8;f++)fixedm|=1ull<<(8+f)|1ull<<(48+f);for(int f=2;f<6;f++)fixedm|=1ull<<f|1ull<<(56+f);
  auto enc=[&](const St&s){u64 k=0;int a=min(s.wn[0],s.wn[1]),b=max(s.wn[0],s.wn[1]),c=min(s.bn[0],s.bn[1]),d=max(s.bn[0],s.bn[1]);
    k=a|b<<6|c<<12|(u64)d<<18; int rr=(s.r[0]==1)|(s.r[1]==6)<<1|(s.r[2]==57)<<2|(s.r[3]==62)<<3; return k|(u64)rr<<24|(u64)s.rights<<28|(u64)s.turn<<32;};
  auto dec=[&](u64 k){St s;s.wn[0]=k&63;s.wn[1]=k>>6&63;s.bn[0]=k>>12&63;s.bn[1]=k>>18&63;int rr=k>>24&15;s.r[0]=rr&1;s.r[1]=rr&2?6:7;s.r[2]=rr&4?57:56;s.r[3]=rr&8?62:63;s.rights=k>>28&15;s.turn=k>>32&1;return s;};
  vector<u64> seen((1ull<<33)/64);vector<u64> q;
  auto add=[&](const St&s){u64 k=enc(s);if(!(seen[k>>6]>>(k&63)&1)){seen[k>>6]|=1ull<<(k&63);q.push_back(k);}};
  St s0{{1,6},{57,62},{0,7,56,63},15,0};add(s0);
  int dx[8]={1,2,-1,-2,1,2,-1,-2},dy[8]={2,1,2,1,-2,-1,-2,-1};
  auto natt=[&](int s,int t){int a=abs(s%8-t%8),b=abs(s/8-t/8);return a*b==2;};
  auto occ=[&](const St&s){u64 o=fixedm;for(int i=0;i<2;i++)o|=1ull<<s.wn[i]|1ull<<s.bn[i];for(int i=0;i<4;i++)o|=1ull<<s.r[i];return o;};
  auto wchk=[&](const St&s){return natt(s.bn[0],4)||natt(s.bn[1],4);}; auto bchk=[&](const St&s){return natt(s.wn[0],60)||natt(s.wn[1],60);};
  // rooks cannot attack a king here: rank 1/8 neighbours c..f are occupied and files are closed by pawns except through empty rank squares a,b/g,h only
  size_t lvl=1,lv=0;printf("levels 1");
  for(size_t h=0;h<q.size();h++){if(h==lvl){printf(" %zu",q.size()-lvl);lvl=q.size();lv++;}St s=dec(q[h]);u64 o=occ(s);
    unsigned char*n=s.turn?s.bn:s.wn;
    for(int i=0;i<2;i++)for(int d=0;d<8;d++){int x=n[i]%8+dx[d],y=n[i]/8+dy[d];if(x<0||x>7||y<0||y>7||(o>>(y*8+x)&1))continue;St t=s;(s.turn?t.bn:t.wn)[i]=y*8+x;if(s.turn?bchk(t):wchk(t))continue;t.turn^=1;add(t);}
    for(int i=2*s.turn;i<2*s.turn+2;i++){int c=s.r[i];int c2=(c%8==0)?c+1:(c%8==1)?c-1:(c%8==7)?c-1:c+1;if(o>>c2&1)continue;St t=s;t.r[i]=c2;t.rights&=~(1<<i);if(s.turn?bchk(t):wchk(t))continue;t.turn^=1;add(t);}
  }
  // compare with predictor: valid, parity, and existence of a valid last move
  auto par=[&](const St&s){int p=0;for(int i=0;i<2;i++)p+=(s.wn[i]%8+s.wn[i]/8)+(s.bn[i]%8+s.bn[i]/8);for(int i=0;i<4;i++)p+=s.r[i]%8+s.r[i]/8;return p&1;};
  int p0=par(s0);u64 bad=0,per[16]={0};for(u64 k:q){St s=dec(k);if((par(s)^p0)!=s.turn)bad++;per[s.rights]++;}
  printf("\nreachable %zu parity violations %llu\n",q.size(),(unsigned long long)bad);
  // enumerate all valid states
  vector<int> sq;for(int i=0;i<64;i++)if(!(fixedm>>i&1))sq.push_back(i);
  u64 V=0,P=0,L=0,miss=0,tot2=0;vector<u64> ex;
  for(int rt=0;rt<16;rt++)for(int rr=0;rr<16;rr++){if(rr&rt)continue;St s=dec((u64)rr<<24);s.rights=rt;u64 o0=fixedm;for(int i=0;i<4;i++)o0|=1ull<<s.r[i];
    vector<int>f;for(int x:sq)if(!(o0>>x&1))f.push_back(x);int m=f.size();
    for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)for(int c=0;c<m;c++)if(c!=a&&c!=b)for(int d=c+1;d<m;d++)if(d!=a&&d!=b)for(int t=0;t<2;t++){
      s.wn[0]=f[a];s.wn[1]=f[b];s.bn[0]=f[c];s.bn[1]=f[d];s.turn=t; if(t?wchk(s):bchk(s))continue;V++; if((par(s)^p0)!=t)continue;P++;
      u64 k=enc(s);bool r=seen[k>>6]>>(k&63)&1;if(!r){miss++;if(ex.size()<2000000)ex.push_back(k);}}}
  printf("valid %llu valid+parity %llu unreachable among them %llu\n",(unsigned long long)V,(unsigned long long)P,(unsigned long long)miss);
  // classify: no valid parity-respecting predecessor (last move)
  u64 nolast=0,other=0;int shown=0;
  for(u64 k:ex){St s=dec(k);u64 o=occ(s);int m=s.turn^1;bool ok=false;
    unsigned char*n=m?s.bn:s.wn;
    for(int i=0;i<2&&!ok;i++)for(int d=0;d<8;d++){int x=n[i]%8+dx[d],y=n[i]/8+dy[d];if(x<0||x>7||y<0||y>7||(o>>(y*8+x)&1))continue;St t=s;(m?t.bn:t.wn)[i]=y*8+x;t.turn=m;if(m?wchk(t):bchk(t))continue;ok=true;}
    for(int i=2*m;i<2*m+2;i++){if(s.rights>>i&1)continue;int c=s.r[i];int c2=(c%8==0)?c+1:(c%8==1)?c-1:(c%8==7)?c-1:c+1;if(o>>c2&1)continue;St t=s;t.r[i]=c2;t.turn=m;if(m?wchk(t):bchk(t))continue;ok=true;}
    if(ok){other++;if(shown++<12){printf("other: wn %d %d bn %d %d r %d %d %d %d rights %d turn %d\n",s.wn[0],s.wn[1],s.bn[0],s.bn[1],s.r[0],s.r[1],s.r[2],s.r[3],s.rights,s.turn);}}else nolast++;}
  printf("of these: no last move %llu, other %llu\n",(unsigned long long)nolast,(unsigned long long)other);
  for(int i=0;i<16;i++)printf("rights %d: %llu\n",i,(unsigned long long)per[i]);
}
