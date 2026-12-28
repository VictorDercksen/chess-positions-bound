// own tables: good placements for alternating game (arg 0) or with outside tempo of White (arg 1)
#include "win.hpp"
int main(int ac,char**av){int tempo=atoi(av[1]);auto L=allCon();string fn=string("good")+av[1]+".bin",sf=string("share")+av[1]+".bin";
 FILE*f=fopen(fn.c_str(),"wb");FILE*g=fopen(sf.c_str(),"wb");mt19937_64 rng(7);vector<u64> P;vector<unsigned> ht;vector<u8> m;vector<unsigned> q;
 long nomain=0,totp=0,totg=0;
 for(auto&c:L){enumP(c,P);size_t N=P.size();totp+=N;size_t H=16;while(H<2*N)H*=2;ht.assign(H,0);auto h=[&](u64 k){return (k*0x9E3779B97F4A7C15ull)>>20&(H-1);};
  for(size_t i=0;i<N;i++){size_t x=h(P[i]);while(ht[x])x=(x+1)&(H-1);ht[x]=i+1;}
  auto find=[&](u64 k){size_t x=h(k);while(P[ht[x]-1]!=k)x=(x+1)&(H-1);return ht[x]-1;};
  vector<u8> good(N,0);bool ok=false;
  if(N)for(int tr=0;tr<40&&!ok;tr++){m.assign(N,0);unsigned p=rng()%N;
    for(int w=0;w<2;w++){q.clear();q.push_back(p*2+w);m[p]|=1<<(2*w+w);
      for(size_t i=0;i<q.size();i++){unsigned s=q[i];unsigned a=s>>1;int sd=s&1;
        auto push=[&](unsigned b){u8 bit=1<<(2*w+(1-sd));if(!(m[b]&bit)){m[b]|=bit;q.push_back(b*2+(1-sd));}};
        if(tempo&&sd==0)push(a);
        moves(P[a],sd,[&](u64 k,int,int){push(find(k));});}}
    size_t n=0;for(size_t i=0;i<N;i++)n+=m[i]==15;
    if(m[p]==15&&2*n>N){ok=true;for(size_t i=0;i<N;i++)good[i]=m[i]==15;totg+=n;}}
  if(!ok)nomain++;
  // shares per strip code
  vector<unsigned> cnt(1458,0);for(size_t i=0;i<N;i++){int code=nib(P[i],0)*81+nib(P[i],1)*9+nib(P[i],2);cnt[2*code]++;cnt[2*code+1]+=good[i];}
  fwrite(&good[0],1,N,f);fwrite(&cnt[0],4,1458,g);
  size_t ng=0;for(u8 x:good)ng+=x;for(int i=0;i<8;i++)printf("%d",c[i]);printf(" %zu %zu\n",N,ng);}
 fclose(f);fclose(g);printf("END contents %zu placements %ld good %ld nomain %ld\n",L.size(),totp,totg,nomain);}
