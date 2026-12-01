#include <algorithm>
#include <array>
#include <cmath>
#include <map>
#include <set>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Row=array<int,4>;constexpr int N=78,K=7;
struct Walk{
 vector<Row> rows;array<vector<pair<int,int>>,N> inc;
 int w[N],loss[N][K]{},weight[975]{},tabu[N][K]{},badCount=0;
 vector<int> faults;array<int,975> index;uint64_t rng=90817293841ULL;
 vector<string> seeds;unordered_set<string> known;ofstream discoveries;
 Walk(string output):discoveries(output,ios::app){
  for(int step=1;3*step<N;step++)for(int x=0;x+3*step<N;x++){
   Row r{x,x+step,x+2*step,x+3*step};for(int j=0;j<4;j++)inc[r[j]].push_back({int(rows.size()),j});rows.push_back(r);
  }
 }
 uint64_t random(){rng^=rng<<13;rng^=rng>>7;return rng^=rng<<17;}
 int excluded(Row const&q,int j){
  int mask=0;for(int u=0;u<4;u++)if(u!=j)mask|=1<<w[q[u]];
  int n=__builtin_popcount(mask);return n==1?127:(n==2?mask:0);
 }
 bool invalid(int id){auto q=rows[id];return (excluded(q,0)&(1<<w[q[0]]))!=0;}
 void adjust(int p,int mask,int d){while(mask){int c=__builtin_ctz(unsigned(mask));mask&=mask-1;loss[p][c]+=d;}}
 void refresh(){
  for(auto &v:loss)fill(begin(v),end(v),0);faults.clear();index.fill(-1);
  for(int id=0;id<int(rows.size());id++){
   auto q=rows[id];if(invalid(id)){index[id]=faults.size();faults.push_back(id);}
   for(int j=0;j<4;j++)adjust(q[j],excluded(q,j),weight[id]);
  }
 }
 void paint(int p,int c){
  int old=w[p];if(c==old)return;
  for(auto [id,where]:inc[p]){
   auto const&q=rows[id];int original[4];for(int j=0;j<4;j++)if(j!=where)original[j]=excluded(q,j);
   w[p]=c;bool fail=invalid(id);
   for(int j=0;j<4;j++)if(j!=where){int next=excluded(q,j);adjust(q[j],original[j]&~next,-weight[id]);adjust(q[j],next&~original[j],weight[id]);}
   if(fail&&index[id]<0){index[id]=faults.size();faults.push_back(id);}
   else if(!fail&&index[id]>=0){int last=faults.back();faults[index[id]]=last;index[last]=index[id];faults.pop_back();index[id]=-1;}
   w[p]=old;
  }w[p]=c;
 }
 void addWeight(int id,int change){
  weight[id]+=change;for(int j=0;j<4;j++)adjust(rows[id][j],excluded(rows[id],j),change);
 }
 int price[975]{};set<vector<int>> seen;
 string canonical(){string z;int colour[7]={-1,-1,-1,-1,-1,-1,-1},next=0;for(int v:w){if(colour[v]<0)colour[v]=next++;z+=char('0'+colour[v]);}return z;}
 bool save(){
  if(faults.empty()){for(int id=0;id<975;id++)if(invalid(id))abort();ofstream f("../witness78.json");f<<'[';for(int i=0;i<78;i++)f<<(i?",":"")<<w[i];f<<"]\n";f.close();cout<<"WITNESS"<<endl;exit(0);}
  if(faults.size()>32)return false;int sum=0;for(int id:faults)sum+=price[id];if(sum>=4090)return false;
  vector<int> key=faults;sort(key.begin(),key.end());if(!seen.insert(key).second)return false;
  string z=canonical();discoveries<<z;for(int i:key)discoveries<<' '<<i;discoveries<<'\n';return true;
 }
 void batch(int restarts,int steps,int maxwords){
  for(int cycle=0;cycle<restarts;cycle++){
   auto s=seeds[random()%seeds.size()];for(int i=0;i<N;i++)w[i]=s[i]=='.'?random()%7:s[i]-'0';for(auto& t:tabu)fill(begin(t),end(t),0);
   int base=(cycle%4==0?4:(cycle%4==1?24:(cycle%4==2?96:256)));for(int id=0;id<975;id++)weight[id]=base+price[id];refresh();int lastSave=-100;
   for(int it=1;it<=steps;it++){
    if(faults.empty()||it-lastSave>=6){if(save()){lastSave=it;if(int(seen.size())>=maxwords)return;}}
    int x=-1,y=-1,delta=2147483647,ties=0;for(int p=0;p<N;p++)for(int c=0;c<K;c++)if(c!=w[p]&&tabu[p][c]<=it){int d=loss[p][c]-loss[p][w[p]];if(d<delta){delta=d;x=p;y=c;ties=1;}else if(d==delta&&random()%++ties==0){x=p;y=c;}}
    if(delta>=0){for(int id:faults)addWeight(id,base*2);}
    if(x<0||random()%100<2){auto q=rows[faults[random()%faults.size()]];x=q[random()%4];y=(w[x]+1+random()%6)%K;}
    int old=w[x];paint(x,y);tabu[x][old]=it+2+random()%8;
   }
  }
 }
};
int main(int argc,char**argv){if(argc!=8)return 2;ifstream seed(argv[1]),prices(argv[2]);if(!seed||!prices)return 2;Walk w(argv[3]);w.rng^=stoull(argv[4])+1;string s;while(seed>>s){if(s.size()!=78)abort();w.seeds.push_back(s);}if(w.seeds.empty())return 2;for(int i=0;i<975;i++){double x;if(!(prices>>x))return 2;w.price[i]=max(0,int(round(4096*x)));}w.batch(stoi(argv[5]),stoi(argv[6]),stoi(argv[7]));cout<<w.seen.size()<<" additional price violations"<<endl;}
