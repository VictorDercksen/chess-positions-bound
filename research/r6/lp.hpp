// small dense dual simplex: min c x, A x >= b, x >= 0, c >= 0. Column storage given by a callback matrix; returns x (not exactly feasible: repair by the caller)
#pragma once
#include <bits/stdc++.h>
using namespace std;
struct LP{ int m,n; vector<double> T; vector<int> bas; int it; // T: (m+1) x (n+1), row m = costs, column n = rhs ; nonbasic columns only (condensed tableau)
 vector<int> nb;
 // A row major m x n
 bool solve(int m_,int n_,const vector<double>&A,const vector<double>&b,const vector<double>&c,vector<double>&x,int maxit=3000){m=m_;n=n_;int W=n+1;T.assign((size_t)(m+1)*W,0);
  for(int i=0;i<m;i++){for(int j=0;j<n;j++)T[i*W+j]=-A[i*n+j];T[i*W+n]=-b[i];}for(int j=0;j<n;j++)T[m*W+j]=c[j]*(1+1e-7*((j*7919)%1013))+1e-9*(1+(j*104729)%997/997.);
  bas.resize(m);nb.resize(n);for(int i=0;i<m;i++)bas[i]=n+i;for(int j=0;j<n;j++)nb[j]=j;
  for(it=0;it<maxit;it++){int r=-1;double mn=-1e-10;for(int i=0;i<m;i++)if(T[i*W+n]<mn)mn=T[i*W+n],r=i;if(r<0)break;double*R=&T[r*W];int e=-1;double br=1e300,bp=0;
   for(int j=0;j<n;j++)if(R[j]<-1e-9){double q=T[m*W+j]/-R[j];if(q<br-1e-13||(q<br+1e-13&&-R[j]>bp)){br=q;e=j;bp=-R[j];}}
   if(e<0)return false;double p=1/R[e];for(int j=0;j<=n;j++)R[j]*=p;R[e]=p;
   for(int i=0;i<=m;i++)if(i!=r){double*Q=&T[i*W];double f=Q[e];if(f==0)continue;Q[e]=0;for(int j=0;j<=n;j++)Q[j]-=f*R[j];Q[e]=-f*p;}
   swap(bas[r],nb[e]);}
  x.assign(n,0);for(int i=0;i<m;i++)if(bas[i]<n)x[bas[i]]=max(0.,T[i*W+n]);return it<maxit;}
};
