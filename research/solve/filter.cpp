// keep the boxes that the corrected solver still proves. args: k < boxes
#include "box.hpp"
int main(int a,char**v){tab();string s;int bad=0;while(getline(cin,s)){istringstream i(s);int t,md,x,y;double p;Bx b;i>>t>>md>>x>>y>>p>>hex;b.k[0]=x;b.k[1]=y;for(auto&q:b.m){unsigned u;i>>u;q=u;}cnt=0;capn=200000;int k=atoi(v[1]);if(md?lost(b,t,k,0):(bool)win(b,t,k))cout<<s<<"\n";else bad++;}cerr<<"dropped "<<bad<<"\n";}
