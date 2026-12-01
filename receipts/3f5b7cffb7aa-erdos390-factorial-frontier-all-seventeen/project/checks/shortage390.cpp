#include <algorithm>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
int main() {
  constexpr int threshold = 1<<20, maxOffset=16, size=threshold*2+maxOffset;
  std::vector<bool> prime(size+1,true);
  prime[0]=prime[1]=false;
  for(int p=2;p*p<=size;p++) if(prime[p]) for(int m=p*p;m<=size;m+=p) prime[m]=false;
  std::vector<int> pi(size+1),two(size+1),three(size+1);
  for(int m=1;m<=size;m++) {
    pi[m]=pi[m-1]+prime[m];int v=m,a=0,b=0;
    while(v%2==0){++a;v/=2;}while(v%3==0){++b;v/=3;}
    two[m]=two[m-1]+a;three[m]=three[m-1]+b;
  }
  std::ofstream out("shortage-survivors.tsv");
  for(int c=0;c<=maxOffset;c++) {
    int count=0,last=0;
    for(int n=239;n<threshold;n++) {
      int m=2*n+c;
      int need=pi[m/3]-pi[m/4];
      int supply=two[m]-2*two[n]+three[m]-2*three[n];
      if(need<=supply) {out<<c<<' '<<n<<'\n';++count;last=n;}
    }
    std::cout<<c<<' '<<count<<' '<<last<<'\n';
  }
}
