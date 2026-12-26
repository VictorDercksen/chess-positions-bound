#include "letters.hpp"
int main(){Letters L; // ratio study at typical n
 for(int n:{18,22,24})for(auto E:vector<array<int,3>>{{5,5,8},{4,6,8},{6,4,8},{6,6,4}}){ double base=0;printf("n=%d Ew=%d Eb=%d j=%d:",n,E[0],E[1],E[2]-4);int j=E[2]-4;
  for(auto s:vector<array<int,3>>{{0,0,0},{1,0,0},{2,0,0},{4,0,0},{0,1,0},{0,2,0},{0,4,0},{0,0,1},{0,0,2},{0,0,4},{2,2,2},{4,4,4}}){vector<Letters::Tab>t;int f=n-s[0]-s[1]-s[2];L.enemy(f,s[0],s[1],s[2],t);double mx=0;for(auto&x:t){double A=0;for(int k=0;k<16&&k<=n;k++)for(int e=0;e<=E[0];e++){int lim=min(E[1],E[0]+E[1]-j-e);for(int q=0;q<=lim;q++)A+=(double)x[k][e]*(double)L.beta[n-k][q];}mx=max(mx,A);}if(!base)base=mx;double p=s[0]+s[1]+s[2]?pow(mx/base,1.0/(s[0]+s[1]+s[2])):1;printf(" %d%d%d:%.3f",s[0],s[1],s[2],p);}puts("");}}
