#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include "log-bins.h"
int main(){
  constexpr int threshold=1<<22, size=threshold*2+100000;
  const int small[]={2,3,5,7,11,13,17,19,23};
  std::vector<bool> flags(size+1,true);flags[0]=flags[1]=false;
  for(int p=2;p*p<=size;p++) if(flags[p])for(int j=p*p;j<=size;j+=p)flags[j]=false;
  std::vector<int> pi(size+1),weight(size+1);
  for(int p:small)for(long long power=p;power<=size;power*=p)
    for(int j=power;j<=size;j+=power) ++weight[j];
  for(int i=1;i<=size;i++){pi[i]=pi[i-1]+flags[i];weight[i]+=weight[i-1];}
  std::ofstream out("sharp-survivors.tsv");
  int survived=0,last=0;
  for(int n=480;n<threshold;n++){
    int j=std::bit_width((unsigned)n)-1;
    int bin=(int)(256LL*(n-(1LL<<j))/(1LL<<j));
    long long L=(long long)j*log_two+bins[bin];
    int h=(int)((__int128)4029639598LL*log_unit*n/((__int128)25970038185LL*L));
    int m=2*n+h;
    if(m>size || 15*h>=n || (long long)n*n<=225LL*m) return 2;
    int demand=0;
    for(int r=1;r<=13;r++)demand+=pi[2*n/(2*r+1)]-pi[n/(r+1)];
    for(int k=2;k<=28;k++)demand+=pi[m/k]-pi[2*n/k];
    demand+=pi[m/30]-pi[2*n/30];
    if(demand<=weight[m]-2*weight[n]){out<<n<<' '<<h<<'\n';++survived;last=n;}
  }
  std::cout<<survived<<" survivors, last "<<last<<"\n";
}
