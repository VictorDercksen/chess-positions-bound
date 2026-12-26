#pragma once
#include "rl.hpp"
static int DX8[8]={1,1,0,-1,-1,-1,0,1},DY8[8]={0,1,1,1,0,-1,-1,-1},KX8[8]={1,2,-1,-2,1,2,-1,-2},KY8[8]={2,1,2,1,-2,-1,-2,-1};
static u64 nbr(int s){u64 m=0;int x=s%8,y=s/8;for(int d=0;d<8;d++){int X=x+DX8[d],Y=y+DY8[d];if(!((X|Y)&~7))m|=1ull<<(Y*8+X);}return m;}
static u64 kni(int s){u64 m=0;int x=s%8,y=s/8;for(int d=0;d<8;d++){int X=x+KX8[d],Y=y+KY8[d];if(!((X|Y)&~7))m|=1ull<<(Y*8+X);}return m;}
static int symm(int s,int g){int x=s%8,y=s/8;if(g&1)x=7-x;if(g&2)y=7-y;if(g&4)swap(x,y);return y*8+x;}
static bool canon(int a,int b){for(int g=0;g<8;g++){int A=symm(a,g),B=symm(b,g);if(make_pair(A,B)<make_pair(a,b)||make_pair(B,A)<make_pair(a,b))return false;}return true;}
static int orbit(int a,int b){set<pair<int,int>> S;for(int g=0;g<8;g++){int A=symm(a,g),B=symm(b,g);S.insert({A,B});S.insert({B,A});}return S.size();}
static int cheb(int a,int b){return max(abs(a%8-b%8),abs(a/8-b/8));}
static bool edge(int s){return s%8==0||s%8==7||s/8==0||s/8==7;}
static void show(u64 R,u64 core,int a,int b){for(int y=7;y>=0;y--){for(int x=0;x<8;x++){int s=y*8+x;putchar(s==a||s==b?'K':!(R>>s&1)?'#':core>>s&1?'.':'o');}puts("");}}
