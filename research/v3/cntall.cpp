// count of V3a over an ordered list of triples, exact integers, restartable.  usage: cntall order smax cut out seconds
#define NOMAIN
#include "cnt3.cpp"
int main(int ac,char**av){ini();initcount("wt.txt");mkcls();int smax=atoi(av[2]);CUT=atof(av[3]);double lim=atof(av[5]);vector<Tr> G[4];for(int f=0;f<4;f++)G[f]=readtr(("g1_"+to_string(f)+".txt").c_str(),"fin.txt",f);set<pair<int,int>> done;{ifstream i(av[4]);string l;while(getline(i,l)){stringstream s(l);int f,k;string e;s>>f>>k;while(s>>e);if(e=="E")done.insert({f,k});}}
  FILE*o=fopen(av[4],"a");fprintf(o,"\n");auto t0=chrono::steady_clock::now();ifstream od(av[1]);int f;size_t gi;double w;while(od>>f>>gi>>w){if(done.count({f,(int)gi}))continue;if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>lim)break;auto&q=G[f][gi];auto L=lines(q.a,q.b,q.x);long n=0,ok=0;map<pair<Sig,array<int,7>>,int> grp;
    skeletons(q.a,q.b,L,smax,[&](u64 seen,u64 F){n++;SkelRes r;if(!skelTest(q,seen,F,L,r))return;ok++;Sig s;gtypes(q,F,L,s);setth(s,q,r);int w[2];array<int,7> k;int zw[2],zb[2];restsq(q.a,q.b,q.x,r.E,seen,F,k[0],k[1],zw,zb);k[2]=zw[0];k[3]=zw[1];k[4]=zb[0];k[5]=zb[1];k[6]=twowindows(r.R0&~r.E,w);if(k[6])grp[{s,k}]++;});
    U sum=sumgroups(grp);fprintf(o,"%d %zu %s%s %s skeletons %ld closed %ld groups %zu tensors %ld t %.0f gross %.4e value %s E\n",f,gi,nm(q.a).c_str(),nm(q.b).c_str(),nm(q.x).c_str(),n,ok,grp.size(),NQ,chrono::duration<double>(chrono::steady_clock::now()-t0).count(),GROSS/SC,str(sum).c_str());fflush(o);GROSS=0;}
  fprintf(o,"\n");fclose(o);}
