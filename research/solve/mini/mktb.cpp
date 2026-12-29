// writes tb.bin: win/draw/loss for all 5x5 positions with at most 4 men
#include "tb.hpp"
int main(){init();TB t;t.build(2);ofstream o("tb.bin",ios::binary);for(auto&q:t.v)o.write((char*)q.data(),q.size());}
