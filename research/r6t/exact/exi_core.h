typedef array<u64,17> P; struct V{P v[2][2][3][3][2][2];};
static bool hit(int f,int k){return (f==1&&(k==2||k==3))||(f==2&&(k==1||k==3))||(f==3&&k==0);}
static void step(V&W,const V&U,int f,int c0){memset(&W,0,sizeof W);for(int c=0;c<2;c++)for(int q=0;q<2;q++)for(int r=0;r<3;r++)for(int n=0;n<3;n++)for(int d=0;d<2;d++)for(int l=0;l<2;l++){P&w=W.v[c][q][r][n][d][l];
  for(int k=0;k<4;k++){int c2=c-hit(f,k);if(c2<0)continue;int q2=q,r2=r,n2=n,d2=d,l2=l,s=0;if(k==0){if(n<2)n2++;else s=1;}else if(k==1){int&x=c0?d2:l2;if(x<1)x++;else s=1;}else if(k==2){if(r<2)r2++;else s=1;}else{if(q<1)q2++;else s=1;}
   const P&b=U.v[c2][q2][r2][n2][d2][l2];for(int i=0;i+s<17;i++)w[i+s]+=b[i];}}}
