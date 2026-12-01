#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;using Row=array<int,4>;using Key=array<uint64_t,4>;
struct Hash {size_t operator()(const Key&k)const noexcept {uint64_t h=0x9e3779b97f4a7c15ULL;for(auto u:k)h^=u+(h<<6)+(h>>2);return h;}};
struct Node{string w;vector<int> bad;};
struct Walk{
 vector<Row> rows;array<vector<int>,78> incident;vector<int> last;array<int,975> reflected{};deque<Node> q;unordered_set<Key,Hash> seen;set<vector<int>> known;array<bool,78> holes{};ofstream families,hfile;int limit;size_t cap;mt19937_64 rng{404827};
 Walk(int k,size_t max,const string&name):families(name,ios::app),hfile(name+".holes",ios::app),limit(k),cap(max){for(int d=1;d<=25;d++){int base=rows.size(),n=78-3*d;for(int a=0;a<n;a++){int id=rows.size();rows.push_back({a,a+d,a+2*d,a+3*d});reflected[id]=base+n-1-a;for(int p:rows.back())incident[p].push_back(id);if(a+3*d==77)last.push_back(id);}}}
 Key encode(const string&w,bool rev){Key key{};int map[7]={-1,-1,-1,-1,-1,-1,-1},n=0;for(int i=0;i<78;i++){int c=w[rev?77-i:i]-'0';if(map[c]<0)map[c]=n++;key[i/21]|=uint64_t(map[c])<<(3*(i%21));}return key;}
 bool add(string w,vector<int> bad){if(bad.empty()){for(auto r:rows){unsigned m=0;for(int p:r)m|=1u<<(w[p]-'0');if(popcount(m)<3)abort();}ofstream f("../witness78.json");f<<'[';for(int i=0;i<78;i++)f<<(i?",":"")<<w[i];f<<"]\n";f.close();cout<<"WITNESS "<<w<<endl;exit(0);}if(seen.size()>=cap)return false;Key key=min(encode(w,false),encode(w,true));if(!seen.insert(key).second)return false;
  sort(bad.begin(),bad.end());if(known.insert(bad).second){families<<w;for(int id:bad)families<<' '<<id;families<<'\n';}
  for(int h:rows[bad.front()])if(!holes[h]){bool ok=true;for(int id:bad)if(find(rows[id].begin(),rows[id].end(),h)==rows[id].end()){ok=false;break;}if(ok){holes[h]=holes[77-h]=true;string p=w;p[h]='.';hfile<<h<<' '<<p<<endl;}}
  q.push_back({move(w),move(bad)});return true;
 }
 void advance(const string&w,vector<int>const&bad){vector<int> internal;for(int id:bad)if(rows[id][0]>0)internal.push_back(id-1);string z=w.substr(1)+'0';array<vector<int>,7> extra;
  for(int id:last){auto r=rows[id];unsigned m=(1u<<(z[r[0]]-'0'))|(1u<<(z[r[1]]-'0'))|(1u<<(z[r[2]]-'0'));int n=popcount(m);unsigned loss=n==1?127u:n==2?m:0u;for(;loss;loss&=loss-1)extra[countr_zero(loss)].push_back(id);}
  for(int c=0;c<7;c++)if(int(extra[c].size()+internal.size())<=limit){z[77]='0'+c;vector<int> b=internal;b.insert(b.end(),extra[c].begin(),extra[c].end());add(z,move(b));}
 }
 void repaint(const string &w, const vector<int> &bad){
  array<array<uint8_t,7>,78> losses{};array<uint8_t,78> removed{};for(int id:bad)for(int v:rows[id])removed[v]++;
  for(int id=0;id<975;id++){auto r=rows[id];unsigned a=1u<<(w[r[0]]-'0'),b=1u<<(w[r[1]]-'0'),c=1u<<(w[r[2]]-'0'),d=1u<<(w[r[3]]-'0');if(popcount(a|b|c|d)==4)continue;unsigned remaining[4]={b|c|d,a|c|d,a|b|d,a|b|c};
   for(int j=0;j<4;j++){unsigned m=remaining[j];int n=popcount(m);for(unsigned loss=n==1?127u:n==2?m:0u;loss;loss&=loss-1)losses[r[j]][countr_zero(loss)]++;}}
  for(int v=0;v<78;v++)for(int col=0;col<7;col++)if(col!=w[v]-'0'&&int(bad.size())-removed[v]+losses[v][col]<=limit){
   string z=w;z[v]='0'+col;Key k=min(encode(z,false),encode(z,true));if(seen.contains(k))continue;vector<int> b;for(int id:bad)if(find(rows[id].begin(),rows[id].end(),v)==rows[id].end())b.push_back(id);
   for(int id:incident[v]){unsigned m=0;for(int p:rows[id])m|=1u<<(z[p]-'0');if(popcount(m)<3)b.push_back(id);}if(int(b.size())>limit)abort();add(z,b);}
 }
 void run(string file){ifstream f(file);string line;vector<Node> seeds;while(getline(f,line)){istringstream s(line);string w;s>>w;vector<int>b;int id;while(s>>id)b.push_back(id);if(w.size()==78&&b.size()<=size_t(limit))seeds.push_back({w,b});}shuffle(seeds.begin(),seeds.end(),rng);for(auto&x:seeds)add(x.w,x.bad);uint64_t n=0;
  while(!q.empty()&&seen.size()<cap){auto x=move(q.front());q.pop_front();repaint(x.w,x.bad);advance(x.w,x.bad);reverse(x.w.begin(),x.w.end());for(int &v:x.bad)v=reflected[v];advance(x.w,x.bad);if(++n%100000==0){families.flush();cout<<n<<" expanded, "<<seen.size()<<" visited, "<<known.size()<<" fault sets"<<endl;}}
  cout<<(q.empty()?"closure complete":"state cap reached")<<", expanded "<<n<<", seen "<<seen.size()<<", fault sets "<<known.size()<<", punctures "<<count(holes.begin(),holes.end(),true)<<endl;
 }
};int main(int argc,char**argv){if(argc!=5)return 2;Walk w(stoi(argv[2]),stoull(argv[3]),argv[4]);w.run(argv[1]);}
