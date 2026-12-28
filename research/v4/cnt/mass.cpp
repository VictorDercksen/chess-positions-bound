// how many skeletons (first men on the lines of both kings, both kings on the edge) carry the mass
#include "../eng6.hpp"
static int symm(int s,int g){int x=s%8,y=s/8;if(g&1)x=7-x;if(g&2)y=7-y;if(g&4)swap(x,y);return y*8+x;}
int main(){ini();auto ed=[](int s){int x=s%8,y=s/8;return x==0||x==7||y==0||y==7;};double tot=0;vector<pair<float,int>> all;vector<double> lw;map<int,double> cm;map<int,long> cn;int ci=0;
 for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(ed(a)&&ed(b)&&dist(a,b)>=2){int best=a*64+b;set<int> orb;for(int g=0;g<8;g++){int p=symm(a,g),q=symm(b,g);orb.insert(p*64+q);orb.insert(q*64+p);}if(*orb.begin()!=a*64+b)continue;double mult=orb.size();
  struct L{int i,e,m;bool k;};vector<L> ln;int K[2]={a,b};for(int i=0;i<2;i++)for(int e=0;e<8;e++){int m=0;bool kk=false;for(int j=0;j<RL[K[i]][e];j++){if(RY[K[i]][e][j]==K[1-i]){kk=true;break;}m++;}if(m)ln.push_back({i,e,m,kk});}
  double cls=0;long n=0;function<void(size_t,u64,u64)> go=[&](size_t k,u64 F,u64 S){if(k==ln.size()){int f=pc(F),s=pc(S);int z=62-f-s,r=26-f;if(r<0||r>z)return;double w=mult*exp(lgamma(z+1)-lgamma(r+1)-lgamma(z-r+1))*pow(.75,f);cls+=w;n++;all.push_back({(float)w,ci});return;}auto&l=ln[k];u64 seen=S;for(int j=0;j<l.m;j++){u64 z=bb(RY[K[l.i]][l.e][j]);if(!(seen&z)||true){if(!(S&z))/* z occupied */{go(k+1,F|z,seen);}}if(F&z)return;seen|=z;}go(k+1,F,seen);};
  // consistency: a square cannot be both first man and seen
  go(0,0,0);cm[ci]=cls;cn[ci]=n;tot+=cls;ci++;}
 sort(all.rbegin(),all.rend());printf("classes %d skeletons %zu\n",ci,all.size());double c=0;size_t j=0;for(double q:{.1,.2,.3,.4,.5,.6,.7,.8,.9}){while(c<q*tot)c+=all[j++].first;printf("%.0f%% of the mass: %zu skeletons\n",100*q,j);}}
