#include "steps.hpp"
int main(){init();S s;node(0,7,8,0,s);T t;t.s=s;t.a.clr();t.s.m[1][0]=8;t.s.tag[1]=8;T u=t;printf("exch15 %d exch11 %d exchP15 %d\n",exch(u,0,1,15),exch(u=t,0,1,11),exchP(u=t,0,1,15));u=t;printf("put c1 %d\n",put(u,0,11,2));puts(pic(u.s).c_str());printf("abs b1 %d\n",absorb(u,1));puts(pic(u.s).c_str());
 u=t;printf("abs b1 %d\n",absorb(u,1));for(int km:{1,2,4,8,3,11,15}){T w=u;printf("put %d: %d\n",km,put(w,0,km,1));}}
