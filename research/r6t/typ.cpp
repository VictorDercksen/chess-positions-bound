// typed constants with the weights of w2.txt: colour-free bound for all tuples (n a b cap, n <= 26), exact numbers (exg.bin) for n >= 19, cap <= n - 12. output: m d n a b cap value colourfree
#include <bits/stdc++.h>
using namespace std;static double wf[16][225][9],cm[17][225][9],C_[40][40];static const int TO[6]={2,3,3,4,4,4},TG[6]={1,2,2,4,4,4},TH[6]={2,3,4,4,6,8};static double WL[6],WH[6];
static int tri(int v,int i){return i==0?v/45:i==1?v/9%5:v%9;} static int sz(int v){return v/45+v/9%5+v%9;}
static bool okv(int v,int t){return tri(v,0)<=TO[t]&&tri(v,1)<=TG[t]&&tri(v,2)<=TH[t];}
int main(){FILE*f=fopen("../data.txt","r");for(auto&x:wf)for(auto&y:x)for(auto&z:y)if(fscanf(f,"%lf",&z)!=1)abort();fclose(f);f=fopen("../cm.txt","r");for(int k=0;k<225;k++)for(int E=0;E<9;E++)for(int F=0;F<16;F++)if(fscanf(f,"%lf",&cm[F][k][E])!=1)abort();fclose(f);
 {ifstream g("w2.txt");for(int i=0;i<6;i++)g>>WL[i]>>WH[i];}
 for(int i=0;i<40;i++){C_[i][0]=1;for(int j=1;j<=i;j++)C_[i][j]=C_[i-1][j-1]+(j<i?C_[i-1][j]:0);}
 struct T{int a,b,cap;double mx[3][6],cf[3][6];};vector<vector<T>> tp(27);for(int n=0;n<=26;n++)for(int a=0;a<9;a++)for(int b=0;b<9;b++){if(n+a+b>30)continue;set<int> cs;for(int ff=0;ff<=min(a,b);ff++){int c=min(38+ff-2*a-2*b-n,16-a-b);if(c>=0&&c>=n-14)cs.insert(c);}for(int c:cs){T t{a,b,c,{},{}};tp[n].push_back(t);}}
 static double iw[6][225],jw[225];for(int v=0;v<225;v++){for(int d=0;d<6;d++)iw[d][v]=okv(v,d)?1/(pow(WL[d],tri(v,0)+tri(v,1))*pow(WH[d],tri(v,2))):0;jw[v]=1/(pow(.75,tri(v,0)+tri(v,1))*pow(.875,tri(v,2)));}
 auto upd=[&](T&t,int i,int j,double v,bool cf){for(int g=0;g<3;g++)if(okv(j,g==0?0:g==1?2:5))for(int d=0;d<6;d++){double r=v*iw[d][i]*jw[j];auto&m=cf?t.cf:t.mx;if(r>m[g][d])m[g][d]=r;}};
 static double PM[225][17][16][9];for(int i=0;i<225;i++){int o=tri(i,0),g=tri(i,1),h=tri(i,2);for(int x=0;x<=o;x++)for(int y=0;y<=g;y++)for(int z=0;z<=h;z++){double w=C_[o][x]*C_[g][y]*C_[h][z];int s=o+g+h-x-y-z;for(int F=0;F<16;F++)for(int E=0;E<9;E++)PM[i][s][F][E]+=w*cm[F][45*x+9*y+z][E];}}
 static double XV[225][16][17][9];
 for(int m=0;m<=26;m++){memset(XV,0,sizeof XV);for(int j=0;j<225;j++){int F0=m-sz(j);if(F0<0)continue;int o=tri(j,0),g=tri(j,1),h=tri(j,2);for(int x=0;x<=o;x++)for(int y=0;y<=g;y++)for(int z=0;z<=h;z++){double w=C_[o][x]*C_[g][y]*C_[h][z];int r=o+g+h-x-y-z,k=45*x+9*y+z;for(int F=r;F<16&&F-r<=F0;F++)for(int s=0;s<17;s++){int fd=s+F0-(F-r);if(fd>15)continue;double b=w*C_[F0][F-r];for(int e=0;e<9;e++)XV[j][F][s][e]+=b*wf[fd][k][e];}}}
  for(int i=0;i<225;i++){int n=m+sz(i);if(n>26)continue;for(int j=0;j<225;j++)if(sz(j)<=m){double X[9][9]={};for(int s=0;s<=sz(i);s++)for(int F=0;F<16;F++){const double*p=PM[i][s][F],*x=XV[j][F][s];if(p[8]==0)continue;for(int E=0;E<9;E++)if(p[E]!=0)for(int e=0;e<9;e++)X[E][e]+=p[E]*x[e];}
    for(auto&t:tp[n]){double v=0;int M=min(8-t.b,t.cap);for(int e=0;e<=M;e++)v+=X[min(8-t.a,t.cap-e)][e];if(v>0)upd(t,i,j,v,true);}}}}
 for(int n=0;n<27;n++)for(auto&t:tp[n])memcpy(t.mx,t.cf,sizeof t.mx);
 {FILE*o=fopen("exg.bin","rb");int h[4];vector<float> g(50625);while(fread(h,4,4,o)==4&&fread(g.data(),4,50625,o)==50625){if(h[0]<19)continue;for(auto&t:tp[h[0]])if(t.a==h[1]&&t.b==h[2]&&t.cap==h[3]){memset(t.mx,0,sizeof t.mx);for(int k=0;k<50625;k++)if(g[k]>0)upd(t,k/225,k%225,g[k]*(1+1.3e-7),false);}}}
 static const int KM[3]={0,2,5};for(int n=0;n<27;n++)for(auto&t:tp[n])for(int g=0;g<3;g++)for(int d=0;d<6;d++)printf("%d %d %d %d %d %d %.12g %.12g\n",KM[g],d,n,t.a,t.b,t.cap,t.mx[g][d],t.cf[g][d]);}
