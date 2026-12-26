#include "tabx.hpp"
int main(){TabX T;for(int F=0;F<16;F++)for(int v=0;v<225;v++){int k=F+T.sz[v];printf("M %d %d",F,v);for(int E=0;E<9;E++)printf(" %s",k<16?str(T.S.CM[0][k][v][E]).c_str():"0");printf("\nD %d %d",F,v);for(int E=0;E<9;E++)printf(" %s",k<16?str(T.WD[k][v][E]).c_str():"0");printf("\n");}
}
