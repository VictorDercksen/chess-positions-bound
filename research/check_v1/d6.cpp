#define main main_p
#include "plan.cpp"
#undef main
int main(int ac,char**av){initg();L3::init();D=allDom();for(int i=1;i+2<ac;i+=3){int a=sq(av[i]),a2=sq(av[i+1]),b=sq(av[i+2]);u64 fix=NB[a]|NB[a2]|NB[b]|1ull<<a|1ull<<a2|1ull<<b;map<string,int> h;for(auto&t:pairsFor(fix,60)){string w="ok";if(kstep(a,a2,b,tm(t),w))w="ok";h[w]++;}printf("%s->%s (%s):",av[i],av[i+1],av[i+2]);for(auto&x:h)printf(" [%s] %d",x.first.c_str(),x.second);puts("");fflush(stdout);}}
