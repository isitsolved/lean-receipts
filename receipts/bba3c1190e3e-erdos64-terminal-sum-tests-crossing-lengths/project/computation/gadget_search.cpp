#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
#include <algorithm>
using namespace std;
struct Search {
  int n,ports,secondA,secondB;
  int need(int v) const {
    int occurrences=(v==0)+(v==1)+(v==secondA)+(v==secondB);
    return occurrences==0 ? 3 : (occurrences==1 ? 1 : 0);
  }
  int adj[8]{}, possible[8]{};
  vector<pair<int,int>> edges;
  map<int,pair<unsigned long long,string>> found;
  unsigned long long examined=0;
  bool path3(int u,int v) {
    for(int A=adj[u];A;A&=A-1)
      if(adj[countr_zero((unsigned)A)] & adj[v]) return true;
    return false;
  }
  bool hasEight(int v,int used) {
    if(popcount((unsigned)used)==8) return adj[v]&1;
    for(int C=adj[v]&~used;C;C&=C-1) {
      int w=countr_zero((unsigned)C);
      if(hasEight(w,used|(1<<w))) return true;
    }
    return false;
  }
  bool classify(int v,int target,int used,int len,bool special,bool allow,int& offsets) {
    if(v==target) {
      if(special) offsets|=1<<(len-1);
      return special || len==3 || len==4;
    }
    for(int C=adj[v]&~used;C;C&=C-1) {
      int w=countr_zero((unsigned)C);
      if(!classify(w,target,used|(1<<w),len+1,special,allow,offsets)) return false;
    }
    if(allow && !special && (v==secondA||v==secondB)) {
      int w=secondA+secondB-v;
      if(!(used&(1<<w)) && !classify(w,target,used|(1<<w),len+1,true,allow,offsets)) return false;
    }
    return true;
  }
  void assess() {
    for(int v=0;v<n;v++) if(popcount((unsigned)adj[v])<need(v)) return;
    ++examined;
    if(n==8 && hasEight(0,1)) return;
    int mask=0;
    if(!classify(0,1,1,0,false,true,mask) || !classify(secondA,secondB,1<<secondA,0,false,false,mask)) return;
    auto& [count,sample]=found[mask];
    ++count;
    if(sample.empty()) for(auto [u,v]:edges) if(adj[u]&(1<<v)) sample+=to_string(u)+to_string(v)+" ";
  }
  void dfs(int i) {
    if(i==(int)edges.size()) { assess();return; }
    auto [u,v]=edges[i];
    possible[u]--;possible[v]--;
    if(popcount((unsigned)adj[u])+possible[u]>=need(u) &&
       popcount((unsigned)adj[v])+possible[v]>=need(v)) dfs(i+1);
    if(!path3(u,v)) {
      adj[u]|=1<<v;adj[v]|=1<<u;
      dfs(i+1);
      adj[u]^=1<<v;adj[v]^=1<<u;
    }
    possible[u]++;possible[v]++;
  }
  void run() {
    // Two distinguished vertex pairs represent the two copies of the trimmed side.
    // A real edge at either location would give a disallowed single-copy closing length of one.
    for(int i=n-1;i>=0;i--) for(int j=i-1;j>=0;j--)
      if(!(i==1&&j==0)&&!(i==secondB&&j==secondA)) {edges.emplace_back(j,i);possible[i]++;possible[j]++;}
    dfs(0);
    for(auto [m,data]:found) cout<<ports<<" "<<n<<" mask "<<m<<" count "<<data.first<<" example "<<data.second<<"\n";
    cout<<ports<<" "<<n<<" examined "<<examined<<"\n";
  }
};
int main(){
  for(int ports=2;ports<=4;ports++) for(int n=ports;n<=8;n++) {
    Search s;s.n=n;s.ports=ports;s.secondA=ports==4?2:0;s.secondB=ports-1;s.run();
  }
}
