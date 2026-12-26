#include "table.hpp"
int main(){Tab T;int n,a,b,cap;double P;FILE*f=fopen("Nbar.bin","wb");vector<double> N;int ln=-1;vector<vector<double>> U[2];while(cin>>n>>a>>b>>cap>>P){if(n!=ln){for(int pc=0;pc<2;pc++){T.build(n,pc);U[pc]=T.U;}ln=n;}for(int pc=0;pc<2;pc++){T.U.swap(U[pc]);T.get(a,b,cap,N);T.U.swap(U[pc]);fwrite(&N[0],8,50625,f);}}}
