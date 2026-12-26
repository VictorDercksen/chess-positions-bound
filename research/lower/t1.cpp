#include "frc.hpp"
int main(){loadCT("comp5.txt","comp6.txt");initWin();int cnt=0;map<int,int> h;for(int m=0;m<4096;m++)h[fullcap(CT[m])]++;for(auto&k:h)printf("cap %d: %d\n",k.first,k.second);
 auto show=[&](u64 O){Clu c=cluster(O);printf("core %d of %d, windows %zu, pig %d\n",__builtin_popcountll(c.core),64-__builtin_popcountll(O),c.w.size(),c.pig);for(int y=7;y>=0;y--){for(int x=0;x<8;x++)putchar(O>>(y*8+x)&1?'#':c.core>>(y*8+x)&1?'.':'?');puts("");}};
 show(0);show(0xFFull);show(0x0000000000000707ull|0xE0E0000000000000ull);show(0x0000000000000707ull|0xE0E0000000000000ull|1ull<<27|1ull<<20|1ull<<42);
 clock_t t=clock();for(int i=0;i<1000;i++)cluster(0x0000000000000707ull|0xE0E0000000000000ull|1ull<<(16+i%30)|1ull<<(16+(i*7)%31)|1ull<<42);printf("%f ms each\n",(clock()-t)/1e6);
}
