// own tables: main strongly connected component of the alternating game for a mask pair (c0=0). ./tab mw mb
// output t/G_mw_mb.bin : bitset per content (good placements), t/S_mw_mb.bin : strip table; line of statistics
#include "win.hpp"
#include "tabs.hpp"
int main(int ac,char**av){ int mw=atoi(av[1]),mb=atoi(av[2]); Conts C; Rank R; char fn[99]; sprintf(fn,"t/G_%d_%d.bin",mw,mb); FILE*fg=fopen(fn,"wb"); sprintf(fn,"t/S_%d_%d.bin",mw,mb); FILE*fs=fopen(fn,"wb");
  int allowed[8]; for(int t=0;t<8;t++){int a=4095; if(t==wN)a&=~mw; if(t==bN)a&=~mb; if(t==wD||t==bD){a=0;for(int i=0;i<12;i++)if(!col(i))a|=1<<i;} if(t==wL||t==bL){a=0;for(int i=0;i<12;i++)if(col(i))a|=1<<i;} allowed[t]=a;}
  // rays
  vector<int> rays[8][12]; static int nx[8][12][4][3],nl[8][12][4]; int nd[8]; memset(nl,0,sizeof nl);
  for(int t=0;t<8;t++)for(int i=0;i<12;i++){int l=i/3,s=i%3; int k=t%4; if(k==3){int c=0; nd[t]=0; for(int j=0;j<12;j++){int a=abs(j/3-l),b=abs(j%3-s);if(a*b==2)rays[t][i].push_back(j);} (void)c;}
     else{ for(int d=0;d<4;d++){int dl=k==0?(d==0)-(d==1):(d&1?1:-1),ds=k==0?(d==2)-(d==3):(d&2?1:-1); int L=l+dl,S=s+ds; while(L>=0&&L<4&&S>=0&&S<3){nx[t][i][d][nl[t][i][d]++]=3*L+S;L+=dl;S+=ds;}} } }
  vector<u64> vis[2]; vector<u32> st,seen0; u64 totP=0,totG=0; int nomain=0,n=C.v.size(); vector<int> sg(6,0); u64 bad50=0;
  for(int ci=0;ci<n;ci++){ Cont c=upk(C.v[ci]); Dense D(R,c); u64 NN=D.size; size_t w=(NN+63)/64; 
    // list of legal placements
    vector<u32> pl; {int m[8]; function<void(int,int,u32)> rec=[&](int t,int occ,u32 ix){ if(t==8){pl.push_back(ix);return;} if(!c.n[t]){rec(t+1,occ,ix);return;} for(int s:R.subs[c.n[t]])if(!(s&occ)&&!(s&~allowed[t])){m[t]=s;rec(t+1,occ|s,ix+(u32)R.rk[s]*D.rad[t]);} }; rec(0,0,0); }
    size_t P=pl.size(); totP+=P;
    // forward reach from (x,side); backward reach from (x,side) = tau(forward reach from (x,1-side)); so good set of start x: F(x,0) & tau F(x,1)
    auto fwd=[&](u32 x,int sd,vector<u64>*V){ for(int k=0;k<2;k++)V[k].assign(w,0); st.clear(); V[sd][x>>6]|=1ull<<(x&63); st.push_back(x<<1|sd); // index below 2^31
       while(!st.empty()){u32 z=st.back();st.pop_back(); int s=z&1; u32 ix=z>>1; int m[8]; D.dec(ix,m); int occ=0;for(int t=0;t<8;t++)occ|=m[t]; for(int t=4*s;t<4*s+4;t++)if(m[t]){ int mm=m[t]; int base=R.rk[mm]; for(int q=mm;q;q&=q-1){int i=__builtin_ctz(q); auto go=[&](int j){ int m2=(mm&~(1<<i))|1<<j; u32 y=ix+(u32)((int)R.rk[m2]-base)*D.rad[t]; u64&W=V[1-s][y>>6]; if(!(W>>(y&63)&1)){W|=1ull<<(y&63);st.push_back(y<<1|(1-s));} };
            if((t&3)==3){for(int j:rays[t][i])if(!(occ>>j&1)&&(allowed[t]>>j&1))go(j);} else for(int d=0;d<4;d++)for(int k=0;k<nl[t][i][d];k++){int j=nx[t][i][d][k];if(occ>>j&1)break;go(j);} } } } };
    // main component: try starts until one with more than half
    vector<u64> A[2],B[2],good(w,0); vector<u64> done(w,0); size_t left=P,g=0; bool found=false; u64 rng=88172645463325252ull+ci; int tries=0; 
    while(P&&left*2>P){ u32 x; do{rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;x=pl[rng%P];}while(done[x>>6]>>(x&63)&1); fwd(x,0,A);fwd(x,1,B); size_t cn=0; vector<u64> G(w); // state (y,0) in SCC(x,0): y in A[0] and (y,0) reaches (x,0) <=> (x,1)->(y,1): B[1]
       for(size_t i=0;i<w;i++){G[i]=A[0][i]&B[1][i]; } // y with (y,0) in the component of (x,0)
       // good: also (y,1) in this component: A[1] & B[0]
       size_t cg=0; for(size_t i=0;i<w;i++){cn+=__builtin_popcountll(G[i]); cg+=__builtin_popcountll(G[i]&A[1][i]&B[0][i]);}
       tries++; if(cg*2>P){found=true;g=cg;for(size_t i=0;i<w;i++)good[i]=G[i]&A[1][i]&B[0][i];break;} for(size_t i=0;i<w;i++){u64 nw=G[i]&~done[i];left-=__builtin_popcountll(nw);done[i]|=nw;} if(tries>4000){fprintf(stderr,"many tries %d %d content %08x\n",mw,mb,C.v[ci]);break;} }
    if(!found){nomain++; printf("nomain %d/%d %08x P=%zu\n",mw,mb,C.v[ci],P); g=0;} totG+=g; if(found&&g*10<P*7)bad50++;
    u64 hd[2]={P,g}; fwrite(hd,8,2,fg); fwrite(good.data(),8,w,fg);
    // strip table for both ends: for each strip multiset: gmax,gmin,number N of placements of the rest on the other nine cells
    for(int sd=0;sd<2;sd++){ int E=sd?0xE00:7; map<u32,array<u32,3>> T; // key: S content ; via arrangement code
       static u32 cntg[6561*2]; static u32 cnta[6561*2]; memset(cntg,0,sizeof cntg);memset(cnta,0,sizeof cnta); for(u32 x:pl){int m[8];D.dec(x,m);int code=0;for(int k=0;k<3;k++){int cell=(sd?9:0)+k,v=0;for(int t=0;t<8;t++)if(m[t]>>cell&1)v=t+1;code=code*9+v;} cnta[code]++; if(good[x>>6]>>(x&63)&1)cntg[code]++;} (void)E;
       vector<array<u32,4>> out; map<u32,int> pos; for(int code=0;code<729;code++)if(cnta[code]){u32 S=0;int k=code;for(int j=0;j<3;j++){if(k%9)S+=1u<<(4*(k%9-1));k/=9;} auto it=pos.find(S); if(it==pos.end()){pos[S]=out.size();out.push_back({S,cntg[code],cntg[code],cnta[code]});} else {auto&o=out[it->second]; o[1]=max(o[1],cntg[code]);o[2]=min(o[2],cntg[code]); if(o[3]!=cnta[code]){fprintf(stderr,"N differs\n");exit(1);} } }
       u32 k=out.size(); fwrite(&k,4,1,fs); fwrite(out.data(),16,k,fs); } }
  fclose(fg);fclose(fs); printf("mask %d/%d contents %d placements %llu good %llu nomain %d below70 %llu\n",mw,mb,n,(unsigned long long)totP,(unsigned long long)totG,nomain,(unsigned long long)bad50); }
