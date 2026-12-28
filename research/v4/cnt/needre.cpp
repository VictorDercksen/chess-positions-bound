// which pawn sets have dead bishop squares, now or after one pawn step back
#include "eng9.hpp"
int main(int ac,char**av){ini();int k=atoi(av[1]);int n=0;for(int i=0;;i++){string fn="nodes/P"+to_string(k)+"_"+to_string(i)+".txt";ifstream f(fn);if(!f.good())break;string t;u64 w,p;f>>t>>hex>>w>>p>>dec;bool d=dbx(w|p);FOR(x,w)if(x/8>1&&dbx(((w|p)&~bb(x))|bb(x-8))) d=true;FOR(x,p)if(x/8<6&&dbx(((w|p)&~bb(x))|bb(x+8)))d=true;if(!d){system(("cp -n "+fn+" nodes9/").c_str());}else n++;}printf("%d sets must be computed again\n",n);}
