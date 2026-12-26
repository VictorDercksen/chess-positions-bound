// Monte Carlo size of V1 (P = empty): membership evaluated from classC.txt
#include "classes.hpp"
int main(int argc,char**argv){auto cl=readClasses("classC.txt");long long N=atoll(argv[1]);mt19937_64 rng(atoi(argv[2]));map<pair<int,int>,pair<int,int>> idx;// ordered pair -> class, symmetry
 for(size_t i=0;i<cl.size();i++)for(int g=0;g<8;g++){idx.insert({{symm(cl[i].a,g),symm(cl[i].b,g)},{i,g}});idx.insert({{symm(cl[i].b,g),symm(cl[i].a,g)},{i,g+8}});}
 vector<int> E;for(int s=0;s<64;s++)if(edge(s))E.push_back(s);double tot=2.0*28*28;double lb=lgamma(63)-lgamma(27)-lgamma(37);map<string,double> C;auto add=[&](string k){C[k]+=1;};vector<double> per(cl.size(),0);
 for(long long it=0;it<N;it++){int kw=E[rng()%28],kb=E[rng()%28];if(cheb(kw,kb)<3)continue;signed char b[64],h[64];memset(b,-1,64);b[kw]=100;b[kb]=101;int fr[62],n=0;for(int s=0;s<64;s++)if(b[s]<0)fr[n++]=s;int cn[2][5]={};int nw=0;for(int i=0;i<26;i++){int j=i+rng()%(62-i);swap(fr[i],fr[j]);int x=rng()&7;b[fr[i]]=x;int c=x>>2,k=x&3;nw+=c==0;cn[c][k==2?3+((fr[i]%8+fr[i]/8)&1):k==3?2:k]++;}
   if(nw<11||nw>15)continue;bool ok=true;for(int c=0;c<2;c++)if(cn[c][0]<1||cn[c][1]<2||cn[c][2]<2||cn[c][3]<1||cn[c][4]<1)ok=false;if(!ok)continue;
   // no check
   auto chk=[&](int k,int me){for(int d=0;d<8;d++){int X=k%8+KX8[d],Y=k/8+KY8[d];if(!((X|Y)&~7)&&b[Y*8+X]==(1-me)*4+3)return true;X=k%8;Y=k/8;while(1){X+=DX8[d];Y+=DY8[d];if((X|Y)&~7)break;int m=b[Y*8+X];if(m<0)continue;if(m<100&&(m>>2)!=me){int q=m&3;if(q==0||q==(d%2?2:1))return true;}break;}}return false;};
   if(chk(kw,0)||chk(kb,1))continue;add("0 edge, no check");if(cn[0][3]+cn[1][3]>4||cn[0][4]+cn[1][4]>4)continue;add("1 bishops<=4");
   auto f=idx.find({kw,kb});if(f==idx.end())continue;auto&c=cl[f->second.first];int g=f->second.second,G=g&7,sw=g>>3;add("2 class exists");
   for(int s=0;s<64;s++){int t=symm(s,G);int m=b[t];if(m>=0&&m<100&&sw)m^=4;h[s]=m;}// h[s]=board in canonical coordinates, colour 0 = king a
   int X=0;bool good=true;int stage=0;u64 Xs=0;int us[2],ac[2];bool rg[2];
   for(int i=0;i<2&&good;i++){auto&K=c.K[i];string st;int gg=-1;for(size_t r=0;r<K.r.size();r++){auto&R=K.r[r];int j=0,m=-1;while(j<(int)R.sq.size()){m=h[R.sq[j]];if(m>=0)break;j++;}
        if(j==(int)R.sq.size()){if(R.L<j){good=false;break;}st+='8';continue;}if(j+1>R.L){good=false;break;}int q=m&3;bool own=m<100&&(m>>2)==i;bool sl=own&&(q==0||q==(R.d%2?2:1));
        if(j==0){if(sl&&R.L>=2&&h[R.sq[1]]<0&&gg<0)gg=r;st+='0';}else if(sl){if(gg<0)gg=r;st+='0';}else st+=char('1'+j);}
      if(!good)break;auto it2=c.T[i].find(st+(char)('A'+gg+1));if(it2==c.T[i].end()){good=false;stage=1;break;}us[i]=it2->second.u;ac[i]=it2->second.acc;Xs|=it2->second.X;X+=pc(it2->second.X);rg[i]=gg>=0;}
   if(!good)continue;add("3 rays and fills");
   for(int i=0;i<2&&good;i++)if(!rg[i]){bool f=false;for(auto&d:c.D)for(int o=0;o<2;o++){int u=o?d.second:d.first,v=o?d.first:d.second;if(h[v]<0&&h[u]>=0&&(h[u]>>2)==i&&(h[u]&3)<2)f=true;}if(!f)good=false;}
   if(!good)continue;add("4 tempo");if(!rg[0]||!rg[1])continue;add("4a ray tempo");if((us[0]&&ac[0]!=11)||(us[1]&&ac[1]!=11))continue;add("4b QRN");int nC=0;int own[2]={0,0};for(int s=0;s<64;s++)if(c.C0>>s&1&&h[s]>=0){nC++;int i=h[s]>>2,q=h[s]&3;int kk=q==3?3:q;if(q!=2&&(ac[i]>>kk&1))own[i]++;}
   if(nC+X>c.A0)continue;add("5 room");if(own[0]<us[0]||own[1]<us[1])continue;add("6 fillers");bool sp=false;for(u64 w:c.W){int n=0,d=0,l=0;for(int s=0;s<64;s++)if(w>>s&1&&h[s]>=0){n++;if((h[s]&3)==2){if((s%8+s/8)%2)l++;else d++;}}if(n<=5&&d<=3&&l<=3)sp=true;}if(!sp)continue;add("7 V1");per[f->second.first]++;}
 double unit=tot*exp(lb)*pow(8,26)/N;for(auto&k:C)printf("%-20s %.4e hits %.0f\n",k.first.c_str(),k.second*unit,k.second);for(size_t i=0;i<cl.size();i++)printf("%c%d%c%d:%.2e ",'a'+cl[i].a%8,cl[i].a/8+1,'a'+cl[i].b%8,cl[i].b/8+1,per[i]*unit);puts("");}
