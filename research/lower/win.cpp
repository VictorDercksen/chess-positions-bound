// completeness of a window WxH: placements of distinguishable men of given classes; union-find over moves inside window
#include <bits/stdc++.h>
using namespace std;
int W,H,S; 
int cx(int s){return s%W;} int cy(int s){return s/W;}
// classes 0 Q 1 R 2 BD(color 0) 3 BL 4 N
int main(int c,char**v){W=atoi(v[1]);H=atoi(v[2]);int m=atoi(v[3]);unsigned obs=c>4?strtoul(v[4],0,0):0;S=W*H;
 int D[8][2]={{1,0},{1,1},{0,1},{-1,1},{-1,0},{-1,-1},{0,-1},{1,-1}};int KN[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
 vector<int> cl(m,0); long long bad=0,tot=0;
 // enumerate multisets
 function<void(int,int)> rec=[&](int i,int lo){ if(i==m){
   // index = base-S number of positions
   long long T=1;for(int k=0;k<m;k++)T*=S; vector<int> par(T,-2);
   vector<int> pos(m);
   auto ok=[&](long long x,unsigned&occ){occ=0;for(int k=0;k<m;k++){int s=x%S;x/=S;pos[k]=s;if((obs>>s&1)||(occ>>s&1))return false;occ|=1u<<s;if(cl[k]==2&&(cx(s)+cy(s))%2)return false;if(cl[k]==3&&(cx(s)+cy(s))%2==0)return false;}return true;};
   vector<int> st; int comps=0; vector<long long> sizes; vector<char> seen(T,0); 
   for(long long x=0;x<T;x++){unsigned occ;if(seen[x])continue;if(!ok(x,occ))continue;comps++;long long sz=0;st.push_back(x);seen[x]=1;
     while(!st.empty()){int y=st.back();st.pop_back();sz++;unsigned oc;ok(y,oc);vector<int>p=pos;long long mul=1;
       for(int k=0;k<m;k++,mul*=S){int s=p[k];
         auto go=[&](int t){long long z=y+(long long)(t-s)*mul;if(!seen[z]){seen[z]=1;st.push_back(z);}};
         if(cl[k]==4){for(auto&d:KN){int X=cx(s)+d[0],Y=cy(s)+d[1];if(X<0||Y<0||X>=W||Y>=H)continue;int t=Y*W+X;if(((obs|oc)>>t)&1)continue;go(t);}}
         else for(int q=0;q<8;q++){if(cl[k]==1&&q%2)continue;if((cl[k]==2||cl[k]==3)&&q%2==0)continue;int X=cx(s),Y=cy(s);while(1){X+=D[q][0];Y+=D[q][1];if(X<0||Y<0||X>=W||Y>=H)break;int t=Y*W+X;if(((obs|oc)>>t)&1)break;go(t);}}}}
     sizes.push_back(sz);}
   tot++; if(comps>1){bad++;sort(sizes.rbegin(),sizes.rend());if(bad<=12){for(int k:cl)putchar("QRdlN"[k]);printf(" comps %d largest",comps);for(size_t i=0;i<sizes.size()&&i<4;i++)printf(" %lld",sizes[i]);puts("");}}
   return;}
  for(int k=lo;k<5;k++){cl[i]=k;rec(i+1,k);}};
 rec(0,0);printf("W%d H%d m%d obs %x: multisets %lld incomplete %lld\n",W,H,m,obs,tot,bad);}
