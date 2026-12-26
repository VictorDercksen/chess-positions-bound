// 1. exhaustive check of the local closure lemmas used in the induction (file words of length <=6, 6 edge states)
// 2. random walks in the kernel space: K1(columns) <= number of captures, always
#include "kauto.hpp"
int main(){ KAuto K(1,5,true); const int INF=99; // edge states: E[0..4] normal, 5 = many
 int n=K.n; auto cost=[&](int e){return e==n-1?2:K.E[e][0]+K.E[e][1]+K.E[e][2]+K.E[e][3];};
 // X(w,l,r) = file cost with flows charged to the edges
 vector<vector<vector<int>>> X(128,vector<vector<int>>(n,vector<int>(n,INF)));
 for(int w=1;w<128;w++)for(int l=0;l<n;l++)for(int r=0;r<n;r++){int a=K.A[w][l*n+r];if(a>=INF)continue;int arr=(l<n-1?K.E[l][0]+K.E[l][2]:0)+(r<n-1?K.E[r][1]+K.E[r][3]:0);if(r==n-1)a-=2;X[w][l][r]=a-arr;if(X[w][l][r]<0){puts("negative");return 1;}}
 auto plus=[&](int e,int comp){ if(e==n-1)return n-1; auto v=K.E[e];v[comp]++;for(int i=0;i<n-1;i++)if(K.E[i]==v)return i;return n-1;};
 auto toS=Local::toS;auto toI=Local::toI; long chk=0,bad=0; auto need=[&](int nw,int nl,int nr,int w,int l,int r,int d){chk++; if(X[w][l][r]<INF&&X[nw][nl][nr]>X[w][l][r]+d){bad++;if(bad<10)printf("bad %s (%d,%d)->%s (%d,%d) %d %d\n",toS(w).c_str(),l,r,toS(nw).c_str(),nl,nr,X[w][l][r],X[nw][nl][nr]);}};
 int z=0;for(int i=0;i<n-1;i++)if(cost(i)==0)z=i; if(X[toI("WB")][z][z]!=0)puts("start bad");
 for(int e=0;e<n;e++)for(int c=0;c<4;c++)if(cost(plus(e,c))>cost(e)+1)puts("edge cost bad");
 int mx=0;for(int w=1;w<128;w++)for(int l=0;l<n;l++)for(int r=0;r<n;r++){ if(X[w][l][r]<INF)mx=max(mx,X[w][l][r]); string u=toS(w);int m=u.size();
  for(int i=0;i<m;i++){bool W=u[i]=='W';string v=u;v.erase(i,1);int nv=toI(v);bool fr=true;for(int j=0;j<m;j++)if(u[j]!=u[i]&&(W?j>i:j<i))fr=false; if(fr)need(nv,l,r,w,l,r,0);
   need(nv,l,r,w,l,r,1); // captured by a piece
   need(nv,l,plus(r,W?0:2),w,l,r,0);need(nv,plus(l,W?1:3),r,w,l,r,0); // leaves to the right / left
   string x=u;x[i]=W?'B':'W';need(toI(x),plus(l,W?2:0),r,w,l,r,0);need(toI(x),l,plus(r,W?3:1),w,l,r,0);} // replaced by an arriving enemy pawn
  for(int c=0;c<2;c++){need(w,plus(l,c?0:2),r,w,l,r,0);need(w,l,plus(r,c?1:3),w,l,r,0);} // capture-promotion onto this file
  if(m<6)for(int i=0;i<=m;i++)for(int c=0;c<2;c++){string x=u;x.insert(i,1,c?'W':'B');need(toI(x),plus(l,c?0:2),r,w,l,r,0);need(toI(x),l,plus(r,c?1:3),w,l,r,0);} }
 printf("local lemmas checked %ld, violated %ld, largest finite X %d\n",chk,bad,mx);
 // random walks
 mt19937_64 g(7);long steps=0,viol=0;map<int,long> tight; for(int it=0;it<3000000;it++){vector<string>f(8,"WB");int c=0,C=1+g()%6;int bias=g()%3;
  while(c<C){ // promotions
   for(int i=0;i<8;i++)if(g()%3==0){string&u=f[i];if(!u.empty()&&u.back()=='W'&&g()%2)u.pop_back();else if(!u.empty()&&u[0]=='B')u.erase(0,1);}
   int i=g()%8;string&u=f[i]; if(g()%8<1){if(!u.empty()){u.erase(g()%u.size(),1);} c++;} else {if(u.empty())continue;int j=i+(g()%2?1:-1);if(j<0||j>7)continue;int k=g()%u.size();char p=u[k];string&v=f[j];vector<int>q;for(size_t a=0;a<v.size();a++)if(v[a]!=p)q.push_back(a); if(!q.empty()&&(int)(g()%4)>bias-1)v[q[g()%q.size()]]=p;else{if(v.size()>=6)continue;v.insert(g()%(v.size()+1),1,p);}f[i].erase(k,1);c++;}
   int w[8];for(int a=0;a<8;a++)w[a]=toI(f[a]);int k=K.eval(w);steps++;if(k>c)viol++;if(k==c)tight[c]++;}}
 printf("random kernel walks: %ld states, violations %ld; tight",steps,viol);for(auto&[a,b]:tight)printf(" c=%d:%ld",a,b);puts("");}
