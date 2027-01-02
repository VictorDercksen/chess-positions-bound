#include "mini.hpp"
int main(int a,char**v){init();Pos p=parse(START);for(int d=1;d<=6;d++)cout<<perft(p,d)<<" ";cout<<"\n";}
