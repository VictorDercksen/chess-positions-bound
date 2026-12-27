#include "steps.hpp"
int main(int c,char**v){init();S e;printf("%d\n",nodeState(atoi(v[1]),atoi(v[2]),atoi(v[3]),0,e,true));puts(pic(e).c_str());}
