#pragma once
#include "eng13.hpp"
struct Sk{float w;int a,b;u64 F,S;};static int symm(int s,int g){int x=s%8,y=s/8;if(g&1)x=7-x;if(g&2)y=7-y;if(g&4)swap(x,y);return y*8+x;}
static bool edg(int s){int x=s%8,y=s/8;return x==0||x==7||y==0||y==7;}
static vector<array<int,3>> classes(){vector<array<int,3>> v;for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(edg(a)&&edg(b)&&dist(a,b)>=2){set<int> o;for(int g=0;g<8;g++){int p=symm(a,g),q=symm(b,g);o.insert(p*64+q);o.insert(q*64+p);}if(*o.begin()==a*64+b)v.push_back({a,b,(int)o.size()});}return v;}
// all skeletons of a king pair with weight at least wmin (weight = number of placements of 26 men with random colours and kinds, relative, times the number of images)
template<class Fn>static void skel(int a,int b,double mult,double wmin,Fn fn){struct L{int i,e,m;};vector<L> ln;int K[2]={a,b};for(int i=0;i<2;i++)for(int e=0;e<8;e++){int m=0;for(int j=0;j<RL[K[i]][e];j++){if(RY[K[i]][e][j]==K[1-i])break;m++;}if(m)ln.push_back({i,e,m});}
 static double lf[80];static bool rd=false;if(!rd){rd=true;for(int i=0;i<80;i++)lf[i]=lgamma(i+1);}
 function<void(size_t,u64,u64)> go=[&](size_t k,u64 F,u64 S){int f=pc(F),s=pc(S);int z=62-f-s,r=26-f;if(r<0||r>z)return;double w=mult*exp(lf[z]-lf[r]-lf[z-r])*pow(.75,f);if(w<wmin)return;if(k==ln.size()){fn(w,F,S);return;}auto&l=ln[k];u64 seen=S;for(int j=0;j<l.m;j++){u64 q=bb(RY[K[l.i]][l.e][j]);if(F&q){go(k+1,F,seen);return;}if(!(seen&q))go(k+1,F|q,seen);seen|=q;}go(k+1,F,seen);};go(0,0,0);}
