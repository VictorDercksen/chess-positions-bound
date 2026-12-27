// size of the component of a member in the graph of quiet moves (positions with side to move, no king attacked before and after; by L1 every edge is reversible). stops at LIM
#include "my.hpp"
#include <unordered_set>
static bool att(const int*b,int k,int byc){for(int d=0;d<8;d++){const Ray&r=RAY[k][d];for(int i=0;i<r.n;i++){int m=b[r.s[i]];if(!m)continue;if((m>>3)==byc&&(lineP(m&7,d)||((m&7)==5&&i==0)))return true;break;}}u64 n=KN[k];while(n){int s=__builtin_ctzll(n);n&=n-1;if(b[s]==(byc*8+4))return true;}return false;}
int main(int ac,char**av){initg();size_t LIM=atol(av[1]);char l[400];long n=0,small=0;size_t mn=1e18;while(fgets(l,400,stdin)){string st;if(strchr(l,'/')){int y=7,x=0;st=string(64,'.');for(char*p=l;*p!=' ';p++){if(*p=='/'){y--;x=0;}else if(isdigit(*p))x+=*p-'0';else st[y*8+x++]=*p;}}else st=string(l,64);
  for(int t0=0;t0<2;t0++){unordered_set<string> V;vector<string> q;string s0=st+char('0'+t0);V.insert(s0);q.push_back(s0);for(size_t h=0;h<q.size()&&q.size()<LIM;h++){string s=q[h];int b[64],t=s[64]-'0',k[2];for(int i=0;i<64;i++){b[i]=strchr(".QRBNK...qrbnk",s[i])-".QRBNK...qrbnk";if((b[i]&7)==5)k[b[i]>>3]=i;}
     for(int i=0;i<64&&q.size()<LIM;i++)if(b[i]&&(b[i]>>3)==t){int kd=b[i]&7;auto go=[&](int j){b[j]=b[i];b[i]=0;int kk[2]={k[0],k[1]};if(kd==5)kk[t]=j;if(!att(b,kk[0],1)&&!att(b,kk[1],0)){string z=s;z[j]=z[i];z[i]='.';z[64]='1'-t;if(V.insert(z).second)q.push_back(z);}b[i]=b[j];b[j]=0;};
       if(kd==4||kd==5){u64 m=kd==4?KN[i]:NB[i];while(m){int j=__builtin_ctzll(m);m&=m-1;if(!b[j])go(j);}}else for(int d=0;d<8;d++)if(lineP(kd,d))for(int e=0;e<RAY[i][d].n&&!b[RAY[i][d].s[e]];e++)go(RAY[i][d].s[e]);}}
   n++;mn=min(mn,q.size());if(q.size()<LIM){small++;printf("SMALL %zu %s\n",q.size(),s0.c_str());}}}
 printf("positions %ld, components below %zu: %ld (smallest seen %zu)\n",n,LIM,small,mn);}
