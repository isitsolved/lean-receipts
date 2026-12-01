#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Row=array<int,4>;
struct Constraint{int id,required;vector<int> sites;};
struct Explore{
 vector<Row> rows;vector<Constraint> constraints;array<vector<int>,78> closes;array<int,975> price{};array<int,78> assignment{},priority{};vector<int> sites,colours;string pattern;vector<int> faults;set<vector<int>> seen;vector<string> seeds;ofstream out;mt19937_64 rng;int budget,emitted,perTemplate;uint64_t nodes=0,local=0,limit;
 Explore(string output,int seed):out(output),rng(seed){for(int d=1;d<=25;d++)for(int a=0;a+3*d<78;a++)rows.push_back({a,a+d,a+2*d,a+3*d});}
 void save(){string w=pattern;for(int p:sites)w[p]='0'+colours[assignment[p]];vector<int> bad;for(int id=0;id<975;id++){unsigned mask=0;for(int p:rows[id])mask|=1u<<(w[p]-'0');if(popcount(mask)<3)bad.push_back(id);}if(bad.empty()){ofstream f("../witness78.json");f<<'[';for(int i=0;i<78;i++)f<<(i?",":"")<<w[i];f<<"]\n";f.close();cout<<"WITNESS "<<w<<endl;exit(0);}if(bad.size()!=faults.size())abort();if(!seen.insert(bad).second)return;out<<w;for(int id:bad)out<<' '<<id;out<<'\n';perTemplate++;emitted++;}
 void branch(int depth,int score,int used){if(nodes++,++local>limit||perTemplate>=4)return;if(depth==int(sites.size())){save();return;}int p=sites[depth],before=faults.size();
  for(int c=0;c<min(int(colours.size()),used+1);c++){assignment[p]=c;int value=score;
   for(int j:closes[depth]){const auto&r=constraints[j];unsigned mask=0;for(int v:r.sites)mask|=1u<<assignment[v];if(popcount(mask)<r.required){value+=price[r.id];faults.push_back(r.id);if(value>=budget)break;}}
   if(value<budget)branch(depth+1,value,max(used,c+1));faults.resize(before);if(local>limit||perTemplate>=4)return;
  }
 }
 void templateSearch(string w,unsigned palette){pattern=w;sites.clear();colours.clear();constraints.clear();faults.clear();priority.fill(0);for(auto&c:closes)c.clear();
  for(int c=0;c<7;c++)if((palette>>c)&1)colours.push_back(c);for(int i=0;i<78;i++)if((palette>>(w[i]-'0'))&1)sites.push_back(i);int fixedCost=0;vector<int> incident(78,0);
  for(int id=0;id<975;id++){unsigned outside=0;vector<int> vars;for(int p:rows[id]){int c=w[p]-'0';if((palette>>c)&1)vars.push_back(p);else outside|=1u<<c;}int need=3-popcount(outside);if(need<=0||(need==1&&!vars.empty()))continue;
   if(need>min(int(colours.size()),int(vars.size()))){fixedCost+=price[id];faults.push_back(id);if(fixedCost>=budget)return;continue;}
   for(int p:vars)incident[p]+=price[id]/int(vars.size());constraints.push_back({id,need,vars});}
  // Close the heavily weighted small constraints early in the recursion.
  array<bool,78> picked{};vector<int> order;for(size_t j=0;j<sites.size();j++){int best=-1,score=-1;priority.fill(0);for(auto&r:constraints){int count=0;for(int p:r.sites)count+=!picked[p];if(count)for(int p:r.sites)if(!picked[p])priority[p]+=price[r.id]/(count*count);}
   for(int p:sites)if(!picked[p]&&priority[p]+incident[p]/5>score){best=p;score=priority[p]+incident[p]/5;}order.push_back(best);picked[best]=true;}
  sites=order;array<int,78> pos{};for(int i=0;i<int(sites.size());i++)pos[sites[i]]=i;for(int i=0;i<int(constraints.size());i++){int last=0;for(int v:constraints[i].sites)last=max(last,pos[v]);closes[last].push_back(i);}perTemplate=0;local=0;branch(0,fixedCost,0);
 }
};
int main(int argc,char**argv){if(argc!=9)return 2;ifstream starts(argv[1]),prices(argv[2]);Explore e(argv[3],stoi(argv[4]));e.budget=4090;e.emitted=0;e.limit=stoull(argv[8]);for(auto &p:e.price){double x;if(!(prices>>x))return 2;p=max(0,int(round(4096*x)));}string w;while(starts>>w)if(w.size()==78&&w.find('.')==string::npos)e.seeds.push_back(w);if(e.seeds.empty())return 2;int k=stoi(argv[7]);vector<unsigned> masks;for(unsigned i=1;i<128;i++)if(popcount(i)==k)masks.push_back(i);for(int i=0;i<stoi(argv[5])&&e.emitted<stoi(argv[6]);i++)e.templateSearch(e.seeds[e.rng()%e.seeds.size()],masks[e.rng()%masks.size()]);cout<<e.emitted<<" encodings, "<<e.nodes<<" nodes"<<endl;}
