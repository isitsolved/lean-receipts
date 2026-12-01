// Cross-check the sharp endpoint using paired moving intervals and a different logarithm bound.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using I = __int128_t;
int main() {
  constexpr int limit = 1 << 22, maxM = 2*limit + 100000;
  std::vector<int> pi(maxM/2+1), budget(maxM+1);
  std::vector<bool> composite(pi.size());
  for(int p=2;p*p<(int)pi.size();++p) if(!composite[p])
    for(int k=p*p;k<(int)pi.size();k+=p) composite[k]=true;
  for(int k=2;k<(int)pi.size();++k) pi[k]=pi[k-1]+!composite[k];
  // Count each power of a small prime once in each valuation prefix.
  for(int p: {2,3,5,7,11,13,17,19,23})
    for(int k=p;k<=maxM;k+=p) {int v=k;do {++budget[k];v/=p;}while(v%p==0);}
  for(int k=1;k<=maxM;++k)budget[k]+=budget[k-1];
  for(int n=2046;n<limit;n++) {
    const int j=std::bit_width((unsigned)n)-1;
    I b=1LL<<j, u=n-b, v=n+b;
    // log(2)>69314718/10^8; log(n/b) >= 2(z+z^3/3), z=(n-b)/(n+b).
    // Floor each term separately at scale 10^8 to keep all products in 128 bits.
    I L=I(j)*69314718+(200000000*u)/v+(200000000*u*u*u)/(3*v*v*v);
    int h=I(4029639598LL)*100000000*n/(I(25970038185LL)*L), m=2*n+h;
    if(m>maxM || 15*h>=n || (long long)n*n<=225LL*m) return 2;
    int skips=pi[m/2]-pi[n]+pi[m/30]-pi[n/15];
    for(int r=1;r<=13;++r) {
      int lower=n/(r+1), split=m/(2*r+2), upper=m/(2*r+1);
      skips+=pi[upper]-pi[split]+2*(pi[split]-pi[lower]);
    }
    if(skips<=budget[m]-2*budget[n])std::cout<<n<<' '<<h<<'\n';
  }
}
