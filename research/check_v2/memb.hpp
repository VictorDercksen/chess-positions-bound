#pragma once
#include "my.hpp"
static vector<u64> BAD;static void loadBad(){FILE*h=fopen("/home/claude/r3/tracks/check_v2/bad0.bin","rb");fseek(h,0,SEEK_END);size_t n=ftell(h)/8;rewind(h);BAD.resize(n);if(fread(&BAD[0],8,n,h)!=n)exit(1);fclose(h);}
static int ALTW=0;/* 1: other choice of the two windows */static Res LAST;
// B[s]: -1 empty, else colour*4+kind (0 Q 1 R 2 B 3 N). returns 0 member; 1 material, 2 check, 10+code stage 1, 5 numbers, 6 window content, 7 not good
static int memb(const int*B,int a,int b){int K[2]={a,b};int n[2][5]={};int tot=0;u64 occ=0;for(int s=0;s<64;s++)if(B[s]>=0){occ|=B1(s);tot++;int k=B[s]&3;n[B[s]>>2][k==2?(DARK>>s&1?2:4):k]++;}
 if(tot!=26)return 1;int w=0;for(int i=0;i<5;i++)w+=n[0][i];if(w<11||w>15)return 1;for(int c=0;c<2;c++){if(n[c][0]<1||n[c][1]<2||n[c][3]<2||n[c][2]<1||n[c][4]<1||n[c][3]>6||n[c][0]+n[c][1]+n[c][3]<7)return 1;}if(n[0][2]+n[1][2]>4||n[0][4]+n[1][4]>4)return 1;
 u64 G=0;u8 nb[64]={};for(int i=0;i<2;i++){FOR(q,NA[K[i]])if(B[q]==(1-i)*4+3)return 2;for(int d=0;d<8;d++)for(int j=0;j<RN[K[i]][d];j++){int q=RY[K[i]][d][j];if(q==K[1-i])break;if(B[q]>=0){if(B[q]>>2!=i&&lineAtt(d,B[q]&3))return 2;G|=B1(q);nb[q]|=1<<i;break;}}}
 Res r=stage1(a,b,G,nb);LAST=r;if(r.code)return 10+r.code;int f[2]={},qn[2]={},qr[2]={};FOR(q,occ&r.Z){int k=B[q]&3,c=B[q]>>2;if(k!=2)f[c]++;if(k==0||k==3)qn[c]++;if(k<2)qr[c]++;}for(int c=0;c<2;c++)if(f[c]<r.m[c]+1||qn[c]<r.h[c]||qr[c]<r.o[c]+1)return 5;
 int w1=-1,w2=-1;int m=r.w.size();if(!ALTW){for(int i=0;i<m&&w2<0;i++)for(int j=i+1;j<m;j++)if(!(WI[r.w[i]]&WI[r.w[j]])){w1=r.w[i];w2=r.w[j];break;}}else{for(int i=m-1;i>=0&&w2<0;i--)for(int j=i-1;j>=0;j--)if(!(WI[r.w[i]]&WI[r.w[j]])){w1=r.w[i];w2=r.w[j];break;}}if(w1<0)w1=r.w[0];
 bool cont=false;for(int x:{w1,w2})if(x>=0){u64 W=WI[x];if(pop(W&occ)>6)continue;int c[2]={},bs[2]={},nn=0;FOR(q,W&occ){int k=B[q]&3;if(k!=2)c[B[q]>>2]++;else bs[DARK>>q&1]++;if(k!=3)nn++;}if(!c[0]||!c[1]||!nn||bs[0]>2||bs[1]>2)continue;cont=true;
  int s0=low(W);bool wide=W>>(s0+3)&1;int x0=s0&7,y0=s0>>3;bool light=(x0+y0)&1;u64 key=0;FOR(q,W&occ){int dx=(q&7)-x0,dy=(q>>3)-y0;if(!wide)swap(dx,dy);if(light)dx=3-dx;int cell=dx*3+dy;int k=B[q]&3,ty=(k<2?0:k==3?3:((dx+dy)&1?2:1))+4*(B[q]>>2);key|=(u64)(ty+1)<<(4*(11-cell));}
  if(!binary_search(BAD.begin(),BAD.end(),key))return 0;}
 return cont?7:6;}
