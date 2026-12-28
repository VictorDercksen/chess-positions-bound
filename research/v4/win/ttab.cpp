// typed window tables.  4x3 window (long side 4), cell = l + 4*s, cell 0 dark.  mask fw: cells where white knights may not stand, fb: black knights.
// types 0 wO 1 wD 2 wL 3 wN 4 bO 5 bD 6 bL 7 bN (O moves like a rook).  mode 0: strict alternation; 1: White may pass; 2: Black may pass.
// output (binary): for each content: key(8 digits), T, G, and for the two end columns (cells 0,4,8 / 3,7,11) for each content of the column: total completions per arrangement, least and largest number of good ones
// usage: ttab fw fb mode mmin mmax out
#include <bits/stdc++.h>
using namespace std;typedef unsigned char uc;
static const int DX[8]={1,0,-1,0,1,-1,-1,1},DY[8]={0,1,0,-1,1,1,-1,-1};static const int KN[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
static vector<int> ry[12][8],kn[2][12];static int pw[8],m,ty[7],mode;static unsigned AL[8];static vector<uc> f1,f2,gd;static vector<int> q,ids;
static void bfs(vector<uc>&f,int id0,int sd0){fill(f.begin(),f.begin()+pw[m],0);q.clear();q.push_back(id0*2+sd0);f[id0]|=1<<sd0;int p[7];while(!q.empty()){int u=q.back();q.pop_back();int id=u>>1,sd=u&1,z=id;unsigned oc=0;for(int i=0;i<m;i++){p[i]=z%12;z/=12;oc|=1u<<p[i];}
  if(mode==sd+1&&!(f[id]>>(1-sd)&1)){f[id]|=1<<(1-sd);q.push_back(id*2+1-sd);}
  for(int i=0;i<m;i++)if(ty[i]>>2==sd){int s=p[i],k=ty[i]&3;auto go=[&](int t){int w=id+(t-s)*pw[i];if(!(f[w]>>(sd^1)&1)){f[w]|=1<<(sd^1);q.push_back(w*2+(sd^1));}};if(k==3){for(int t:kn[sd][s])if(!(oc>>t&1))go(t);}else for(int d=k?4:0;d<(k?8:4);d++)for(int t:ry[s][d]){if(oc>>t&1)break;go(t);}}}}
static void en(int i,unsigned oc,int id){if(i==m){ids.push_back(id);return;}for(unsigned a=AL[ty[i]]&~oc;a;a&=a-1){int s=__builtin_ctz(a);en(i+1,oc|1u<<s,id+s*pw[i]);}}
int main(int ac,char**av){unsigned fw=atoi(av[1]),fb=atoi(av[2]);mode=atoi(av[3]);int m0=atoi(av[4]),m1=atoi(av[5]);pw[0]=1;for(int i=1;i<8;i++)pw[i]=pw[i-1]*12;unsigned dk=0;
 for(int s=0;s<12;s++){int x=s%4,y=s/4;if(!((x+y)&1))dk|=1u<<s;for(int d=0;d<8;d++){int X=x+DX[d],Y=y+DY[d];while(X>=0&&Y>=0&&X<4&&Y<3){ry[s][d].push_back(Y*4+X);X+=DX[d];Y+=DY[d];}}for(auto&k:KN){int X=x+k[0],Y=y+k[1];if(X>=0&&Y>=0&&X<4&&Y<3){int t=Y*4+X;if(!(fw>>t&1))kn[0][s].push_back(t);if(!(fb>>t&1))kn[1][s].push_back(t);}}}
 AL[0]=AL[4]=4095;AL[1]=AL[5]=dk;AL[2]=AL[6]=4095&~dk;AL[3]=4095&~fw;AL[7]=4095&~fb;f1.resize(pw[m1]);f2.resize(pw[m1]);gd.resize(pw[m1]);
 string fn=av[6];FILE*o=fopen((fn+".tmp").c_str(),"w");int bad=0,all=0;double low=1;static int pos[2][12];for(int s=0;s<12;s++)pos[0][s]=s%4==0?s/4+1:0,pos[1][s]=s%4==3?s/4+1:0;mt19937 g(1);
 for(m=m0;m<=m1;m++){vector<int> n(8,0);function<void(int,int)> go=[&](int k,int left){if(k==7){n[7]=left;int w=n[0]+n[1]+n[2]+n[3],b=m-w;if((!w&&mode!=1)||(!b&&mode!=2))return;if(n[1]+n[5]>3||n[2]+n[6]>3)return;
   int j=0;for(int i=0;i<8;i++)for(int e=0;e<n[i];e++)ty[j++]=i;ids.clear();en(0,0,0);long T=ids.size(),G=0;all++;if(T){fill(gd.begin(),gd.begin()+pw[m],0);for(int tr=0;tr<8&&!G;tr++){int x=ids[g()%T];bfs(f1,x,0);if(!(f1[x]>>1&1))continue;bfs(f2,x,1);if(!(f2[x]&1))continue;long c=0;for(int id:ids)if(mode?((f1[id]==3)):(f1[id]==3))c++;if(2*c<=T)continue;
      /* mode 0: reversal of moves (X,s)->(X,1-s) inverts the graph, so F(x,0)=F(x,1) is the component.  modes 1,2: a pass of side p from (X,p) to (X,1-p) reverses to itself: (X,1-p with sides exchanged) = (X,p)->(X,1-p); the same holds */
      G=c;for(int id:ids)gd[id]=f1[id]==3;}}
   if(!G)bad++;else low=min(low,(double)G/T);for(int i=0;i<8;i++)fputc('0'+n[i],o);
   // strips
   int p5[8];p5[0]=1;for(int i=1;i<8;i++)p5[i]=p5[i-1]*4;static vector<int> A[2],B[2];if(G)for(int e=0;e<2;e++){A[e].assign(p5[m],0);B[e].assign(p5[m],0);}
   map<string,array<long,3>> M[2];if(G){for(int id:ids){int k0=0,k1=0,z=id;for(int i=0;i<m;i++,z/=12){k0+=pos[0][z%12]*p5[i];k1+=pos[1][z%12]*p5[i];}A[0][k0]++;B[0][k0]+=gd[id];A[1][k1]++;B[1][k1]+=gd[id];}
    for(int e=0;e<2;e++)for(int k=0;k<p5[m];k++)if(A[e][k]){string t(8,'0');for(int i=0,z=k;i<m;i++,z/=4)if(z%4)t[ty[i]]++;auto it=M[e].find(t);if(it==M[e].end())M[e][t]={A[e][k],B[e][k],B[e][k]};else{it->second[1]=min<long>(it->second[1],B[e][k]);it->second[2]=max<long>(it->second[2],B[e][k]);}}}
   fprintf(o," %ld %ld %zu %zu\n",T,G,M[0].size(),M[1].size());for(int e=0;e<2;e++)for(auto&t:M[e])fprintf(o,"%s %ld %ld %ld\n",t.first.c_str(),t.second[0],t.second[1],t.second[2]);return;}
   for(int e=0;e<=left;e++){n[k]=e;go(k+1,left-e);}n[k]=0;};go(0,m);}
 fclose(o);rename((fn+".tmp").c_str(),fn.c_str());printf("%u %u mode %d men %d-%d contents %d without main component %d lowest share %.3f\n",fw,fb,mode,m0,m1,all,bad,low);}
