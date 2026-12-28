#define main main0
#include "trans8.cpp"
#undef main
int main(int ac,char**av){ini();u64 w=0,p=0;w=strtoull(av[1],0,16);p=strtoull(av[2],0,16);T0=26-pc(w|p);int cnt[4]={0};
 set<pair<int,int>> bad;for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(edg(a)&&edg(b)&&dist(a,b)>=2){St S0;if(!closed(S0,a,b,w,p))continue;NORMZ[0]=NORMZ[1]=0;useclr();purge(S0);vector<St> C;for(int way=0;way<8;way++){St S=S0;bkstart(S);useclr();if(canonN(S,way)&&parkall(S))C.push_back(S);}
  for(int i=0;i<2;i++)FOR(t,KA[S0.K[i]])if(edg(t)&&dist(t,S0.K[1-i])>=2){bool g=false,h=false;St T;for(int o=0;o<3&&!g;o++){ORDER=o;bkstart(S0);g=kingstep(S0,i,t,T,40,2500);}for(auto&c:C)for(int o=0;o<3&&!h;o++){ORDER=o;h=kingstep(c,i,t,T,40,2500);}cnt[g*2+h]++;if(C.size()&&!g&&!h&&(ac>3))printf("%s%s %d->%s\n",nm(a).c_str(),nm(b).c_str(),i,nm(t).c_str());if(!g&&h&&ac>3)printf("NEW %s%s %d->%s\n",nm(a).c_str(),nm(b).c_str(),i,nm(t).c_str());}}
 printf("steps: neither %d, canonical only %d, general only %d, both %d\n",cnt[0],cnt[1],cnt[2],cnt[3]);}
