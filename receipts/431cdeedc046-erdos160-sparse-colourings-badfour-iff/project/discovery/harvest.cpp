#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Row=array<int,4>;
struct Collection {
 vector<Row> rows;array<vector<pair<int,int>>,78> incident;array<int,975> reflected{};map<vector<int>,string> examples;set<int> singletons;
 Collection(){map<Row,int> index;for(int d=1;d<=25;d++)for(int a=0;a+3*d<78;a++){Row q={a,a+d,a+2*d,a+3*d};int id=rows.size();rows.push_back(q);index[q]=id;for(int i=0;i<4;i++)incident[q[i]].emplace_back(id,i);}for(int i=0;i<975;i++){Row r;for(int j=0;j<4;j++)r[j]=77-rows[i][3-j];reflected[i]=index.at(r);}}
 int mask(const string&w,const Row&q,int omit=-1){int m=0;for(int i=0;i<4;i++)if(i!=omit)m|=1<<(w[q[i]]-'0');return m;}
 void record(string w,vector<int> bad){sort(bad.begin(),bad.end());if(bad.empty()){ofstream f("../witness78.json");f<<'[';for(int i=0;i<78;i++)f<<(i?",":"")<<w[i];f<<"]\n";f.close();cout<<"WITNESS "<<w<<endl;exit(0);}vector<int> rev;for(int id:bad)rev.push_back(reflected[id]);sort(rev.begin(),rev.end());if(rev<bad){swap(rev,bad);reverse(w.begin(),w.end());}if(bad.size()==1){singletons.insert(bad[0]);singletons.insert(reflected[bad[0]]);}examples.try_emplace(bad,w);}
 void visit(string w,int limit){vector<int> bad;for(int id=0;id<975;id++)if(popcount(unsigned(mask(w,rows[id])))<3)bad.push_back(id);if(bad.size()<=limit)record(w,bad);
  for(int v=0;v<78;v++){
   vector<int> outside;for(int id:bad)if(find(rows[id].begin(),rows[id].end(),v)==rows[id].end())outside.push_back(id);if(int(outside.size())>limit)continue;
   array<vector<int>,7> losses;for(auto [id,j]:incident[v]){unsigned other=mask(w,rows[id],j);int n=popcount(other);if(n>=3)continue;unsigned forbidden=n==1?127u:other;while(forbidden){int c=countr_zero(forbidden);forbidden&=forbidden-1;losses[c].push_back(id);}}
   char old=w[v];for(int c=0;c<7;c++)if(c!=old-'0'&&int(outside.size()+losses[c].size())<=limit){w[v]=char('0'+c);auto faults=outside;faults.insert(faults.end(),losses[c].begin(),losses[c].end());record(w,faults);}w[v]=old;
  }
 }
};
int main(int argc,char**argv){if(argc!=4)return 2;ifstream in(argv[1]);ofstream out(argv[2]);if(!in||!out)return 2;int bound=stoi(argv[3]);Collection s;string w;int i=0;while(in>>w){if(w.size()!=78)abort();auto h=w.find('.');if(h==string::npos)s.visit(w,bound);else{for(int c=0;c<7;c++){w[h]=char('0'+c);s.visit(w,bound);}}if(++i%1000==0)cout<<i<<" seeds, "<<s.examples.size()<<" distinct families, "<<s.singletons.size()<<" single-row witnesses"<<endl;}
 for(auto &[bad,w]:s.examples){out<<w;for(int id:bad)out<<' '<<id;out<<'\n';}cout<<"Finished "<<i<<" seeds, "<<s.examples.size()<<" fault sets, "<<s.singletons.size()<<" individual rows"<<endl;}
