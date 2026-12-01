#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Row=array<int,4>;
struct Explorer{
 vector<Row> rows;array<vector<int>,78> ends;array<int,975> price{},reflection{};vector<int> bad;string w;set<vector<int>> seen;ofstream out;int cap,local=0;uint64_t nodes=0;
 Explorer(string output,int cap):out(output),cap(cap){for(int d=1;d<=25;d++){int base=rows.size(),len=78-3*d;for(int a=0;a<len;a++){int id=rows.size();rows.push_back({a,a+d,a+2*d,a+3*d});ends[a+3*d].push_back(id);reflection[id]=base+len-1-a;}}}
 void save(){vector<int> key=bad;sort(key.begin(),key.end());if(!seen.insert(key).second)return;if(key.empty()){for(auto r:rows){unsigned m=0;for(int u:r)m|=1u<<(w[u]-'0');if(popcount(m)<3)abort();}ofstream f("../witness78.json");f<<'[';for(int i=0;i<78;i++)f<<(i?",":"")<<w[i];f<<"]\n";f.close();cout<<"WITNESS "<<w<<endl;exit(0);}out<<w;for(int id:key)out<<' '<<id;out<<'\n';local++;}
 void dfs(int p,int score){if(local>=2||seen.size()>=size_t(cap))return;nodes++;if(p==78){save();return;}array<int,7> costs{};array<vector<int>,7> newBad;
  for(int id:ends[p]){auto q=rows[id];unsigned v=(1u<<(w[q[0]]-'0'))|(1u<<(w[q[1]]-'0'))|(1u<<(w[q[2]]-'0'));int n=popcount(v);unsigned loss=n==1?127u:n==2?v:0u;for(;loss;loss&=loss-1){int c=countr_zero(loss);costs[c]+=price[id];newBad[c].push_back(id);}}
  auto n=bad.size();for(int c=0;c<7;c++)if(score+costs[c]<4090){w[p]='0'+c;bad.insert(bad.end(),newBad[c].begin(),newBad[c].end());dfs(p+1,score+costs[c]);bad.resize(n);if(local>=2)break;}
 }
 void prefix(string const&word,vector<int> const&faults,int k){bad.clear();int cost=0;for(int id:faults)if(rows[id][0]>=k){bad.push_back(id-k);cost+=price[id-k];if(cost>=4090)return;}local=0;w=word.substr(k)+string(k,'0');dfs(78-k,cost);}
};
int main(int argc,char**argv){if(argc!=6)return 2;ifstream starts(argv[1]),prices(argv[2]);if(!starts||!prices)return 2;Explorer e(argv[3],stoi(argv[5]));for(int &p:e.price){double x;if(!(prices>>x))return 2;p=max(0,int(round(4096*x)));}vector<pair<string,vector<int>>> seeds;string l;while(getline(starts,l)){istringstream s(l);string w;s>>w;int id;vector<int> f;while(s>>id)f.push_back(id);if(w.size()==78&&f.size()<=12)seeds.emplace_back(w,f);}shuffle(seeds.begin(),seeds.end(),mt19937_64(stoull(argv[4])));for(auto &[w,f]:seeds){for(int o=0;o<2;o++){for(int k=1;k<=12;k++)e.prefix(w,f,k);reverse(w.begin(),w.end());for(int &v:f)v=e.reflection[v];}if(e.seen.size()>=size_t(e.cap))break;}cout<<e.seen.size()<<" additional weighted families, "<<e.nodes<<" prefix nodes"<<endl;}
