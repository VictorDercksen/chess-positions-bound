// from the closed state with unknown (not attacking) men next to the kings to the clean node; triples of the author's table; mask squares are empty
#include "steps.hpp"
static u64 mask0;
int main(int c,char**v){init();int f=atoi(v[1]);ifstream in("../v3/v3a/g1_"+string(v[1])+".txt");string l;long nc=0,n=0,ok=0,um=0,eq=0;map<string,int> w;FILE*o=fopen(v[2],"w");while(getline(in,l)){stringstream ss(l);string x;vector<string> tk;while(ss>>x)tk.push_back(x);int a=stoi(tk[0]),b=stoi(tk[1]),p=stoi(tk[2]);u64 mask=stoull(tk.back());n++;S s;if(!nodeState(a,b,p,0,s,true)){w["no closed state"]++;continue;}
 S e;if(!nodeState(a,b,p,0,e)){w["no node"]++;continue;}
 if(s.U&~mask)um++;if(s.U==mask)eq++;s.U&=~mask;if(s.U){w["unknown squares outside the mask"]++;continue;}
int nt[2]={stoi(tk[4])%10+stoi(tk[4])/10,stoi(tk[5])%10+stoi(tk[5])/10};static mt19937 rg(4);T t;bool good=false,okk=false;
 for(int at=0;at<60&&!okk;at++){for(int i=0;i<2;i++)capE[i]=at<50?1+nt[i]:2,capT[i]=at<40?1:2;t.s=s;t.a.clr();e.U=0;
 good=true;for(endHelp=0;endHelp<2&&(!good||!endHelp);endHelp++)for(bool ch=true;ch;){ch=false;good=true;vector<int> qs=lst((KG[a]|KG[b])&t.s.F&~CO);if(at)shuffle(qs.begin(),qs.end(),rg);for(int q:qs){int i=KG[a]>>q&1?0:1;if(!t.s.m[q][1-i])continue;bool g=false;for(int km:{15,11,7,3}){if((NA[t.s.K[1-i]]>>q&1)?km>7:km<8)continue;T u=t;if(exchP(u,i,q,km)){t=u;g=ch=true;break;}}if(!g)good=false;}}
 FOR(z,t.s.F&CO&(KG[a]|KG[b])){nc++;if(!freeCorner(t,z)){good=false;}}
 if(at%2){for(int q:lst((KG[a]|KG[b])&t.s.F&~CO)){int i=KG[a]>>q&1?0:1;if(t.s.m[q][1-i])good=false;}}if(!good)continue;restore(t);okk=sameNode(t.s,e);if(okk&&at)w["needed several orders"]++;if(okk&&at>=40)w["needed 2 QR or 2 N"]++;}
 if(!good){w["exchange"]++;printf("FAIL %s%s%s\n%s",sq(a).c_str(),sq(b).c_str(),sq(p).c_str(),pic(t.s).c_str());continue;}
 if(!okk){w["end differs"]++;if(w["end differs"]<=3){printf("END %s%s%s:",sq(a).c_str(),sq(b).c_str(),sq(p).c_str());FOR(z,t.s.F)printf(" %s/%d/%d",sq(z).c_str(),t.s.tag[z],t.s.m[z][0]|t.s.m[z][1]<<4);puts("");}continue;}ok++;fprintf(o,"%d %d %d",a,b,p);t.a.out(o);}
 printf("corners freed %ld\n",nc);printf("parkings %ld, at most %d men\n",nPark,maxPark);printf("file %d triples %ld ok %ld; my unknown squares equal to the mask %ld, outside the mask %ld\n",f,n,ok,eq,um);for(auto&x:w)printf("  %s %d\n",x.first.c_str(),x.second);}
