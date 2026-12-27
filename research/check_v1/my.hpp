// own reading of REPORT 6.1 (written before opening mem1.cpp). Squares a1=0,b1=1,..,h8=63.
// piece codes: 0 empty, 1 Q 2 R 3 B 4 N 5 K; +8 for black
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <map>
#include <set>
#include <algorithm>
#include <random>
#include <functional>
using namespace std; typedef uint64_t u64;
static const int DX[8]={1,1,0,-1,-1,-1,0,1},DY[8]={0,1,1,1,0,-1,-1,-1};
struct Ray{int n;int s[7];int d;};
static Ray RAY[64][8]; static u64 KN[64],NB[64]; static int nr[64]; static int RI[64][8];
static bool dark(int s){return ((s&7)+(s>>3))%2==0;} static const u64 DARK=0xAA55AA55AA55AA55ull;
static void initg(){for(int s=0;s<64;s++){nr[s]=0;KN[s]=NB[s]=0;for(int d=0;d<8;d++){Ray&r=RAY[s][d];r.n=0;r.d=d;int f=s&7,q=s>>3;for(;;){f+=DX[d];q+=DY[d];if(f<0||f>7||q<0||q>7)break;r.s[r.n++]=q*8+f;}if(r.n){RI[s][nr[s]++]=d;NB[s]|=1ull<<r.s[0];}}
 for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++)if(a*a+b*b==5){int f=(s&7)+a,q=(s>>3)+b;if(f>=0&&f<8&&q>=0&&q<8)KN[s]|=1ull<<(q*8+f);}}}
struct Row{int u,u1,acc;u64 X;};
struct Conf{int id,a,b,orb,A0;u64 C0;int L[2][8];vector<u64> W;map<string,Row> T[2];};
static vector<Conf> CF;
static bool lineP(int t,int d){return t==1||(d%2==0?t==2:t==3);}
static void load(const char*fn){FILE*f=fopen(fn,"r");char buf[4096];int ti=-1;while(fgets(buf,4096,f)){vector<string> t;for(char*p=strtok(buf," \n");p;p=strtok(0," \n"))t.push_back(p);if(t.empty())continue;
 if(t[0]=="CLASS"){Conf c;c.id=CF.size();c.a=stoi(t[1]);c.b=stoi(t[2]);c.orb=stoi(t[3]);c.C0=stoull(t[4]);c.A0=stoi(t[5]);CF.push_back(c);ti=-1;}
 else if(t[0]=="L"){Conf&c=CF.back();int i=1;for(int j=0;j<nr[c.a];j++)c.L[0][j]=stoi(t[i++]);for(int j=0;j<nr[c.b];j++)c.L[1][j]=stoi(t[i++]);if(i!=(int)t.size())abort();}
 else if(t[0]=="W"){for(size_t i=1;i<t.size();i++)CF.back().W.push_back(stoull(t[i]));}
 else if(t[0]=="ORD"){} else if(t[0]=="T")ti++;
 else{Row r{stoi(t[2]),stoi(t[3]),stoi(t[4]),stoull(t[5])};string k=t[0]+"/"+t[1];if(CF.back().T[ti].count(k))abort();CF.back().T[ti][k]=r;}}fclose(f);}
static const char* SC[16][2]={{"a1","g1"},{"a1","h1"},{"a1","h2"},{"a1","h4"},{"a1","h5"},{"a1","h7"},{"a1","h8"},{"b1","h2"},{"b1","h4"},{"b1","h5"},{"b1","h7"},{"b1","b8"},{"b1","d8"},{"b1","e8"},{"b1","g8"},{"d1","h5"}};
static int sq(const char*c){return c[0]-'a'+8*(c[1]-'1');}
static bool isStart(int a,int b){for(auto&c:SC)if(sq(c[0])==a&&sq(c[1])==b)return true;return false;}
// state of king side w (0 king a white,1 king b black) or "" if none
static string rayState(const Conf&c,int w,const int*bd){int k=w?c.b:c.a;string s;int g=-1;for(int i=0;i<nr[k];i++){const Ray&r=RAY[k][RI[k][i]];int L=c.L[w][i];int j=0;while(j<r.n&&!bd[r.s[j]])j++;
   if(j==r.n){if(L<r.n)return "";s+='8';continue;}
   if(j>=L)return "";                      // first man beyond the limit
   int m=bd[r.s[j]];bool own=(m>>3)==w;bool lp=lineP(m&7,r.d);
   if(!own){ if(lp)return ""; if((m&7)==3&&0)return ""; if((m&7)==5)return ""; }
   if(own&&lp){s+='0';if(g<0){if(j>=1)g=i;else if(L>=2&&r.n>=2&&!bd[r.s[1]])g=i;}}
   else if(j==0)s+='0'; else s+=char('0'+j+1);}
 if(g<0)return "";s+='/';s+=char('0'+g);return s;}
static bool classF(const int*bd){int c[2][6]={};int bdk=0,bl=0,n[2]={0,0};for(int s=0;s<64;s++)if(bd[s]){int t=bd[s]&7,w=bd[s]>>3;n[w]++;if(t==3){if(dark(s)){c[w][3]++;bdk++;}else{c[w][0]++;bl++;}}else c[w][t]++;}
 if(n[0]+n[1]!=28||n[0]<12||n[0]>16)return false;if(bdk>4||bl>4)return false;for(int w=0;w<2;w++)if(c[w][1]<1||c[w][2]<2||c[w][4]<2||c[w][3]<1||c[w][0]<1||c[w][5]!=1)return false;return true;}
static bool fillsOK(int q,int r,int n,int u,int u1,int acc){ // u men needed, u1 of kinds acc (bits Q1 R2 N8), one Q/R left over
 int a[3]={q,r,n};int A[3]={acc&1,(acc>>1)&1,(acc>>3)&1};for(int i=0;i<=min(u1,a[0]*A[0]);i++)for(int j=0;j+i<=u1&&j<=a[1]*A[1];j++){int k=u1-i-j;if(k<0||k>a[2]*A[2])continue;int q2=q-i,r2=r-j,n2=n-k;int v=u-u1; // any kinds
   if(q2+r2+n2>=v&&q2+r2>=1&&q2+r2+n2-v>=1)return true;}return false;}
// normalized board: white king on c.a, black on c.b. reason codes
static int memConf(const Conf&c,const int*bd,int*why=0){string s0=rayState(c,0,bd),s1=rayState(c,1,bd);if(s0.empty()||s1.empty())return 0;auto i0=c.T[0].find(s0),i1=c.T[1].find(s1);if(i0==c.T[0].end()||i1==c.T[1].end())return 0;
 // tables accept
 for(int w=0;w<2;w++){u64 k=KN[w?c.b:c.a];while(k){int s=__builtin_ctzll(k);k&=k-1;if(bd[s]==(w?4:12))return -1;}}
 int n=0,cnt[2][8]={};u64 occ=0,bdd=0,bll=0;for(int s=0;s<64;s++)if(bd[s]){occ|=1ull<<s;if((bd[s]&7)==3)(dark(s)?bdd:bll)|=1ull<<s;if(c.C0>>s&1){n++;cnt[bd[s]>>3][bd[s]&7]++;}}
 const Row&r0=i0->second,&r1=i1->second;if(n>c.A0-__builtin_popcountll(r0.X)-__builtin_popcountll(r1.X))return -2;
 bool ok=false;for(u64 W:c.W)if(__builtin_popcountll(occ&W)<=5&&__builtin_popcountll(bdd&W)<=3&&__builtin_popcountll(bll&W)<=3)ok=true;if(!ok)return -3;
 if(!fillsOK(cnt[0][1],cnt[0][2],cnt[0][4],r0.u,r0.u1,r0.acc))return -4;if(!fillsOK(cnt[1][1],cnt[1][2],cnt[1][4],r1.u,r1.u1,r1.acc))return -4;return 1;}
static int memNorm(const int*bd,int a,int b,int*cid=0){ // kings normalized
 if((a==1)){int n[2]={0,0};for(int s=0;s<64;s++)if(bd[s])n[bd[s]>>3]++;if(n[0]<13||n[1]<13)return 0;}
 for(auto&c:CF)if(c.a==a&&c.b==b){int r=memConf(c,bd);if(r==0)continue;if(cid)*cid=c.id;return r;}return 0;}
static int symsq(int g,int s){int f=s&7,r=s>>3;if(g&1)f=7-f;if(g&2)r=7-r;if(g&4)swap(f,r);return r*8+f;}
static void transform(const int*bd,int g,int cs,int*o){for(int s=0;s<64;s++){int m=bd[s];o[symsq(g,s)]=m?(cs?m^8:m):0;}}
