#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Row=array<int,4>;
struct Explorer{
 vector<Row> rows;array<vector<int>,78> close;array<int,975> price{};vector<int> sites,bad;array<int,78> colours;vector<string> seeds;set<vector<int>> seen;ofstream out;mt19937_64 rng;int emitted=0,local=0;uint64_t nodes=0,nodeLimit=10000;
 Explorer(string output,int salt):out(output),rng(salt){for(int d=1;d<=25;d++)for(int a=0;a+3*d<78;a++)rows.push_back({a,a+d,a+2*d,a+3*d});}
 int failures(int id){unsigned mask=0;for(int u:rows[id])mask|=1u<<colours[u];return popcount(mask)<3;}
 void record(){vector<int> faults=bad;sort(faults.begin(),faults.end());if(!seen.insert(faults).second)return;string w;for(int c:colours)w+=char('0'+c);if(faults.empty()){for(int i=0;i<975;i++)if(failures(i))abort();ofstream f("../witness78.json");f<<'[';for(int i=0;i<78;i++)f<<(i?",":"")<<colours[i];f<<"]\n";f.close();cout<<"WITNESS "<<w<<endl;exit(0);}out<<w;for(int id:faults)out<<' '<<id;out<<'\n';emitted++;local++;}
 void branch(int depth,int score){if(++nodes>nodeLimit||local>=3)return;if(depth==int(sites.size())){record();return;}int v=sites[depth],before=bad.size();int orig=colours[v];array<int,7> vals{};for(int id:close[depth]){unsigned other=0;for(int u:rows[id])if(u!=v)other|=1u<<colours[u];int n=popcount(other);unsigned banned=n<2?127u:n==2?other:0u;for(;banned;banned&=banned-1)vals[countr_zero(banned)]+=price[id];}
  array<int,7> order{0,1,2,3,4,5,6};stable_sort(order.begin(),order.end(),[&](int a,int b){return vals[a]<vals[b];});for(int c:order){int cost=score+vals[c];if(cost>=4090)break;colours[v]=c;for(int id:close[depth])if(failures(id))bad.push_back(id);branch(depth+1,cost);bad.resize(before);if(nodes>nodeLimit||local>=3)break;}colours[v]=orig;
 }
 void templateSearch(string seed,int mode){if(rng()&1)reverse(seed.begin(),seed.end());int width=5+rng()%22;int start=rng()%(79-width);array<bool,78> free{};
  if(mode==0){int shift=1+rng()%12;seed=seed.substr(shift)+seed.substr(0,shift);for(int i=78-shift;i<78;i++)free[i]=true;}
  if(mode==1)for(int i=start;i<start+width;i++)free[i]=true;
  for(int i=0;i<78;i++)colours[i]=seed[i]-'0';
  if(mode>=2){for(int id=0;id<975;id++)if(failures(id)){auto q=rows[id];if(mode==2)for(int v:q)free[v]=true;else free[q[rng()%4]]=true;}
   if(mode==4){int modulus=3+rng()%4,res=rng()%modulus;for(int i=res;i<78;i+=modulus)free[i]=true;}
   else if(mode==5){int a=rng()%7,b=rng()%7;for(int i=0;i<78;i++)if(colours[i]==a||colours[i]==b)free[i]=true;}
   else while(count(free.begin(),free.end(),true)<width)free[rng()%78]=true;
  }
  vector<int> active;bad.clear();int cost=0;
  for(int id=0;id<975;id++){unsigned fixed=0;bool vars=false;for(int p:rows[id]){if(free[p])vars=true;else fixed|=1u<<colours[p];}if(popcount(fixed)>=3)continue;if(!vars){cost+=price[id];bad.push_back(id);if(cost>=4090)return;}else active.push_back(id);}
  sites.clear();array<int,78> pos{};pos.fill(-1);for(auto&c:close)c.clear();
  while(true){array<int,78> score{};for(int id:active){int n=0;for(int p:rows[id])n+=free[p]&&pos[p]==-1;if(n)for(int p:rows[id])if(free[p]&&pos[p]==-1)score[p]+=(1+price[id])/(n*n);}
   int v=-1;for(int i=0;i<78;i++)if(free[i]&&pos[i]==-1&&(v<0||score[i]>score[v]))v=i;if(v<0)break;pos[v]=sites.size();sites.push_back(v);}
  for(int id:active){int last=-1;for(int v:rows[id])last=max(last,pos[v]);close[last].push_back(id);}local=0;nodes=0;branch(0,cost);
 }
};
int main(int argc,char**argv){if(argc!=7)return 2;ifstream starts(argv[1]),prices(argv[2]);Explorer e(argv[3],stoi(argv[4]));string w;while(starts>>w)if(w.size()==78&&w.find('.')==string::npos)e.seeds.push_back(w);if(e.seeds.empty())return 2;for(int &p:e.price){double x;if(!(prices>>x))return 2;p=max(0,int(round(4096*x)));}for(int i=0;i<stoi(argv[5])&&e.emitted<stoi(argv[6]);i++)e.templateSearch(e.seeds[e.rng()%e.seeds.size()],i%6);cout<<e.emitted<<" new words"<<endl;}
