#include "l3.hpp"
#include <fstream>
#include <sstream>
int main(int ac,char**av){initg();L3::init();load("../lower/classV1.txt");vector<vector<int>> O;{ifstream f("../lower/classV1.txt");string l;while(getline(f,l)){istringstream is(l);string t;is>>t;if(t=="ORD"){O.emplace_back();int x;while(is>>x)O.back().push_back(x);}}}
 int g=0,tot=0;for(auto&c:CF)if(isStart(c.a,c.b)){tot++;L3::Sys S;vector<int> o;string how;bool ok=L3::check(c.C0,c.A0,&O[c.id],S,o,how);bool st=ok;if(ok)for(u64 w:c.W)st&=L3::startWin(S,w);g+=ok&&st;printf("conf %d |C0| %d A0 %d %s (%s) start windows %s\n",c.id,PC(c.C0),c.A0,ok?"OK":"FAIL",how.c_str(),st?"ok":"FAIL");fflush(stdout);}printf("%d of %d\n",g,tot);}
