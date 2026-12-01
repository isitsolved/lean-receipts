#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
struct Item{bitset<78> pts;bitset<975> events;string word;};
int main(int argc,char**argv){
 if(argc!=3)return 2;ifstream input(argv[1]);string word;set<string> all;
 while(input>>word){all.insert(word);reverse(word.begin(),word.end());all.insert(word);}
 vector<Item> classes;for(auto w:all){Item s;s.word=w;for(int i=0;i<78;i++)s.pts[i]=w[i]=='1';int id=0;
  for(int d=1;3*d<78;d++)for(int x=0;x+3*d<78;x++){int n=0;for(int j=0;j<4;j++)n+=s.pts[x+j*d];if(n>2)abort();s.events[id++]=n==2;}classes.push_back(s);}
 ofstream output(argv[2]);long long disjoint=0,compatible=0;
 for(unsigned i=0;i<classes.size();i++)for(unsigned j=0;j<i;j++){
  const auto &a=classes[i],&b=classes[j];
  if((a.pts&b.pts).any())continue;disjoint++;
  if((a.events&b.events).any())continue;
  output<<a.word<<" "<<b.word<<"\n";compatible++;
 }
 cout<<classes.size()<<" classes "<<disjoint<<" disjoint pairs "<<compatible<<" compatible pairs"<<endl;
}
