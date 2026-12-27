// one marked man: type 8 (value 9) = marked man of base type tau (0..7, white if <4). Is every (good placement, choice of the marked man of that type) in one component?
#include "win.hpp"
static void rec(int c,Con&r,int mk,int tau,int left,u64 k,vector<u64>&o){if(c==12){if(!left)o.push_back(k);return;}if(left>12-c)return;rec(c+1,r,mk,tau,left,k,o);
 for(int t=0;t<8;t++)if(r[t]&&fits(t,c)){r[t]--;rec(c+1,r,mk,tau,left-1,k|setn(c,t+1),o);r[t]++;} if(mk&&fits(tau,c))rec(c+1,r,0,tau,left-1,k|setn(c,9),o);}
int main(int ac,char**av){int tempo=atoi(av[1]);auto L=allCon();vector<u64>P;vector<unsigned>ht,q;vector<u8>m;mt19937_64 rng(5);long done=0,bad=0;
 ifstream f(tempo?"tab1.txt":"tab0.txt");string s;size_t n0,g0;
 for(auto&c:L){f>>s>>n0>>g0;if(!g0)continue;if(c[1]+c[5]>4||c[2]+c[6]>4)continue;
  for(int tau=0;tau<8;tau++){if(c[tau]<2)continue;Con r=c;r[tau]--;P.clear();rec(0,r,1,tau,tot(c),0,P);size_t N=P.size();sort(P.begin(),P.end());size_t H=16;while(H<2*N)H*=2;ht.assign(H,0);auto h=[&](u64 k){return (k*0x9E3779B97F4A7C15ull)>>20&(H-1);};
   for(size_t i=0;i<N;i++){size_t x=h(P[i]);while(ht[x])x=(x+1)&(H-1);ht[x]=i+1;}auto find=[&](u64 k){size_t x=h(k);while(P[ht[x]-1]!=k)x=(x+1)&(H-1);return ht[x]-1;};
   auto mv=[&](u64 k,int side,auto F){for(int a=0;a<12;a++){int v=nib(k,a);if(!v)continue;int t=v==9?tau:v-1;if((t>>2)!=side)continue;u64 b=k&~setn(a,15);int kd=t&3;if(kd==3){for(int e:G.kn[a])if(!nib(k,e))F(b|setn(e,v));}else{int d0=kd==0?0:4;for(int d=d0;d<d0+4;d++)for(int e:G.ray[a][d]){if(nib(k,e))break;F(b|setn(e,v));}}}};
   size_t best=0;for(int tr=0;tr<12&&best!=g0*c[tau];tr++){m.assign(N,0);unsigned p=rng()%N;for(int w=0;w<2;w++){q.clear();q.push_back(p*2+w);m[p]|=1<<(3*w);for(size_t i=0;i<q.size();i++){unsigned a=q[i]>>1;int sd=q[i]&1;auto push=[&](unsigned b){u8 bit=1<<(2*w+1-sd);if(!(m[b]&bit)){m[b]|=bit;q.push_back(b*2+1-sd);}};if(tempo&&!sd)push(a);mv(P[a],sd,[&](u64 k){push(find(k));});}}
     size_t n=0;for(size_t i=0;i<N;i++)n+=m[i]==15;if(m[p]==15)best=max(best,n);}
   done++;if(best!=g0*c[tau]){bad++;printf("marked %s tau %d N %zu best %zu expected %zu\n",s.c_str(),tau,N,best,g0*(size_t)c[tau]);}
  }}
 printf("END game %d contents x type %ld, not full %ld\n",tempo,done,bad);}
