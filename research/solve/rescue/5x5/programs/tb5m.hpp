// 5-men tables: white K+2 men, black K+1 man (other colouring by flipping). 2 bits per position.
#pragma once
#include "tb.hpp"
#include <sys/mman.h>
#include <fcntl.h>
#include <unistd.h>
static Pos flip(const Pos&x){auto f=[](B32 b){B32 r=0;for(int i=0;i<5;i++)r|=((b>>(5*i))&31)<<(5*(4-i));return r;};Pos y;for(int c=0;c<2;c++){y.o[c]=f(x.o[c^1]);for(int k=0;k<6;k++)y.p[c][k]=f(x.p[c^1][k]);}y.t=x.t^1;return y;}
struct TB5{static const size_t NN=19531250;vector<array<int,3>> cf;int id[5][5][5];vector<const uint8_t*> v;
 TB5(){memset(id,-1,sizeof id);for(int a=0;a<5;a++)for(int b=a;b<5;b++)for(int c=0;c<5;c++)cf.push_back({a,b,c});stable_sort(cf.begin(),cf.end(),[](auto&p,auto&q){auto n=[](auto&z){return (z[0]==0)+(z[1]==0)+(z[2]==0);};return n(p)<n(q);});for(size_t i=0;i<cf.size();i++)id[cf[i][0]][cf[i][1]][cf[i][2]]=i;v.resize(cf.size());}
 bool mapf(size_t c){int f=open(("t5/"+to_string(c)).c_str(),O_RDONLY);if(f<0)return false;void*p=mmap(0,(NN+3)/4,PROT_READ,MAP_SHARED,f,0);close(f);if(p==MAP_FAILED)return false;v[c]=(const uint8_t*)p;return true;}
 static bool loc(const Pos&x,const TB5&T,int&c,size_t&ix){int q[2],n=0,b=-1;size_t i=x.t;i=(i*25+__builtin_ctz(x.p[0][K]))*25+__builtin_ctz(x.p[1][K]);for(int k=0;k<5;k++)for(B32 m=x.p[0][k];m;m&=m-1){if(n==2)return false;q[n++]=k;i=i*25+__builtin_ctz(m);}if(n!=2)return false;for(int k=0;k<5;k++)if(x.p[1][k]){b=k;i=i*25+__builtin_ctz(x.p[1][k]);}c=T.id[q[0]][q[1]][b];ix=i;return true;}
 // 5-men position with 3 men against 2
 int get(const Pos&x)const{int n=__builtin_popcount(x.o[0]);int c;size_t i;if(n==3){loc(x,*this,c,i);}else if(n==2){Pos y=flip(x);loc(y,*this,c,i);}else return -1;return v[c][i>>2]>>(2*(i&3))&3;}
};
