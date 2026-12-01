#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using B=uint64_t;
struct Class{string word;bitset<975> claimed;};
int main(int argc,char**argv){
 if(argc!=4)return 2;ifstream fileA(argv[1]),fileB(argv[2]);ofstream out(argv[3]);
 set<string> initial;string w;while(fileA>>w){initial.insert(w);reverse(w.begin(),w.end());initial.insert(w);}
 array<array<vector<int>,78>,78> pairs;int id=0;
 for(int d=1;3*d<78;d++)for(int x=0;x+3*d<78;x++){int positions[4]={x,x+d,x+2*d,x+3*d};
  for(int j=0;j<4;j++)for(int t=0;t<j;t++)pairs[positions[t]][positions[j]].push_back(id);id++;}
 int blocks=(initial.size()+63)/64;vector<Class> first;
 vector<vector<B>> masks(10*256,vector<B>(blocks));
 auto claims=[&](const string&s){bitset<975> result;vector<int> seen;for(int p=0;p<78;p++)if(s[p]=='1'){
  for(int q:seen)for(int r:pairs[q][p]){if(result[r])abort();result.set(r);}seen.push_back(p);}return result;};
 auto chunk=[&](string const&s,int g){int m=0;for(int i=8*g;i<min(78,8*g+8);i++)if(s[i]=='1')m|=1<<(i%8);return m;};
 for(auto&word:initial){int i=first.size();first.push_back({word,claims(word)});
  for(int g=0;g<10;g++){int m=chunk(word,g);for(int allowed=(~m)&255,sub=allowed;;sub=(sub-1)&allowed){masks[g*256+sub][i/64]|=B(1)<<(i%64);if(!sub)break;}}}
 B tested=0,pairsFound=0,disjoint=0;
 while(fileB>>w){
  auto claim=claims(w);array<const B*,10> selected;for(int g=0;g<10;g++)selected[g]=masks[g*256+chunk(w,g)].data();
  for(int j=0;j<blocks;j++){
   B avail=selected[0][j]&selected[1][j]&selected[2][j]&selected[3][j]&selected[4][j]&selected[5][j]&selected[6][j]&selected[7][j]&selected[8][j]&selected[9][j];
   disjoint+=__builtin_popcountll(avail);
   while(avail){int i=64*j+__builtin_ctzll(avail);avail&=avail-1;
    if((first[i].claimed&claim).none()){out<<first[i].word<<" "<<w<<'\n';pairsFound++;}}
  }
  if(++tested%100000==0)cout<<tested<<" candidates "<<pairsFound<<" viable pairs"<<endl;
 }
 cout<<"end "<<tested<<" oriented representatives tested "<<disjoint<<" disjoint pairs, "<<pairsFound<<" compatible"<<endl;
}
