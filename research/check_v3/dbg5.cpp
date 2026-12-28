#include "steps.hpp"
// dbg4 K k x  ops: a<sq> absorb, 0<sq>:km put white, 1<sq>:km put black
int main(int c,char**v){init();auto P=[&](const char*s){return s[0]-'a'+8*(s[1]-'1');};S s;nodeState(P(v[1]),P(v[2]),P(v[3]),0,s,true);s.U=0;T t;t.s=s;t.a.clr();for(int i=4;i<c;i++){why="";bool r;if(v[i][0]=='p')r=park(t,P(v[i]+1));else if(v[i][0]=='-')r=absorb(t,P(v[i]+1));else r=put(t,v[i][0]-'0',atoi(v[i]+4),P(v[i]+1));printf("%s -> %d %s n %d R %d\n%s\n",v[i],r,why,t.s.n(),pop(t.s.R),pic(t.s).c_str());}}
