#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using ll=long long;using big=__int128_t;
struct Div{ll d,phi;int mu;std::vector<std::pair<ll,ll>> terms;std::vector<std::pair<ll,int>> squarefree;};
std::string digits(big x){std::string s;if(!x)return "0";assert(x>0);while(x){s.push_back('0'+x%10);x/=10;}std::reverse(s.begin(),s.end());return s;}
int main(){
 std::ifstream src("strong-candidates.tsv");std::ofstream proof("strong-exact-minima.tsv");
 ll m,l,h,moduli=0,total=0;long double minRatio=1e20;
 while(src>>m>>l>>h){
  std::vector<std::pair<ll,int>> fac;ll temp=m;
  for(ll p=2;p<=temp/p;++p)if(temp%p==0){int a=0;while(temp%p==0){temp/=p;++a;}fac.emplace_back(p,a);}if(temp>1)fac.emplace_back(temp,1);
  std::vector<ll> ds{1};for(auto [p,a]:fac){auto sz=ds.size();ll power=1;for(int e=1;e<=a;e++){power*=p;for(size_t i=0;i<sz;i++)ds.push_back(ds[i]*power);}}
  std::unordered_map<ll,Div> lookup;lookup.reserve(2*ds.size());
  for(ll d:ds){ll ph=d;int mu=1;std::vector<std::pair<ll,int>> sf{{1,1}};
   for(auto [p,a]:fac)if(d%p==0){ph-=ph/p;if(d/p%p==0)mu=0;else mu=-mu;auto sz=sf.size();for(size_t i=0;i<sz;i++)sf.emplace_back(sf[i].first*p,-sf[i].second);}
   std::vector<std::pair<ll,ll>> terms;for(auto [g,sign]:sf)if(d/g<=h)terms.emplace_back(d/g,sign*(d/g));lookup.emplace(d,Div{d,ph,mu,std::move(terms),std::move(sf)});
  }
  ll phi=lookup.at(m).phi;
  auto partial=[&](const Div& data,ll n){ll val=data.phi;for(auto [k,c]:data.terms)val+=c*(n/k);return val;};
  // Initial trace by grouping one coordinate by gcd with the order.
  ll n=l-1;big tr=0;for(ll d:ds){const auto& data=lookup.at(d);ll cnt=(d==1),cap=n/(m/d);for(auto [k,sg]:data.squarefree)cnt+=sg*(cap/k);tr+=big(cnt)*(phi/data.phi)*partial(data,n);}
  // Direct integer check for every subsequent n. Array terms above the cap give only the known constant phi(d).
  big least=0;ll arg=0;for(n=l;n<=h;n++){
   ll d=m/std::gcd(m,n),e=d/std::gcd(d,n);const auto& a=lookup.at(d);const auto& b=lookup.at(e);
   tr+=big(2)*(phi/a.phi)*partial(a,n)-big(phi/b.phi)*b.mu;
   big delta=tr-big(n+1)*phi;if(delta<=0){std::cerr<<"Bound failed at "<<m<<' '<<n<<'\n';return 2;}
   if(!arg || delta<least){least=delta;arg=n;}++total;
   minRatio=std::min(minRatio,(long double)tr/phi/(n+1));
  }
  proof<<m<<' '<<arg<<' '<<digits(least)<<' '<<phi<<'\n';if(++moduli%4000==0)std::cout<<moduli<<' '<<total<<'\n'<<std::flush;
 }
 std::cout<<moduli<<" moduli and "<<total<<" positive exact excesses over n+1. Least ratio "<<(double)minRatio<<'\n';
}
