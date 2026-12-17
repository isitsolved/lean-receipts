// Small header substitute for the headerless clang bundled with Lean.
using size_t=decltype(sizeof(0));
using uint64_t=unsigned long long;
extern "C" int puts(const char*);
extern "C" int printf(const char*,...);
extern "C" int fflush(void*);
extern "C" int atoi(const char*);
extern "C" void exit(int);
extern "C" void *malloc(size_t);
extern "C" void free(void*);
#define stdout nullptr
#define stderr nullptr
#define fprintf(dest,...) printf(__VA_ARGS__)
#define assert(x) do{if(!(x)){printf("failed line %d: %s\n",__LINE__,#x);fflush(nullptr);exit(1);}}while(0)
inline void* operator new(size_t,void* p)noexcept{return p;}
namespace std{
template<class T>struct initializer_list{
    const T* b;size_t n;
    constexpr const T* begin()const{return b;}
    constexpr const T* end()const{return b+n;}
};
}
using namespace std;
template<class X,class Y>struct pair{X first;Y second;pair(X x,Y y):first(x),second(y){}};
template<class T>T min(T a,T b){return a<b?a:b;}
template<class T>T max(T a,T b){return a>b?a:b;}
template<class T>T min(initializer_list<T> x){T a=*x.begin();for(auto y:x)a=min(a,y);return a;}
int abs(int x){return x<0?-x:x;}
template<class T>struct vector{
    T*p=nullptr;size_t n=0,c=0;
    vector()=default;
    explicit vector(size_t k,T t=T()){reserve(k);while(n<k)push_back(t);}
    vector(initializer_list<T>x){for(auto&a:x)push_back(a);}
    vector(const vector& o){reserve(o.n);for(auto&t:o)push_back(t);}
    vector(vector&&o){swap(*this,o);}
    vector&operator=(vector o){swap(*this,o);return *this;}
    friend void swap(vector&a,vector&b){auto t=a.p;a.p=b.p;b.p=t;auto i=a.n;a.n=b.n;b.n=i;i=a.c;a.c=b.c;b.c=i;}
    void reserve(size_t k){
        if(k<=c)return;
        T*q=(T*)malloc(sizeof(T)*k);assert(q);
        for(size_t i=0;i<n;i++){new(q+i)T(static_cast<T&&>(p[i]));p[i].~T();}
        free(p);p=q;c=k;
    }
    void push_back(const T&t){T a=t;reserve(n==c?n*2+1:c);new(p+n++)T(static_cast<T&&>(a));}
    template<class X,class Y>void emplace_back(X x,Y y){reserve(n==c?n*2+1:c);new(p+n++)T(x,y);}
    T& operator[](size_t i)const{assert(i<n);return p[i];}
    T*begin()const{return p;}T*end()const{return p+n;}
    T&back()const{return (*this)[n-1];}
    size_t size()const{return n;}
    void insert(T*e,T*b,T*z){assert(e==end());while(b!=z)push_back(*b++);}
    ~vector(){for(size_t i=0;i<n;i++)p[i].~T();free(p);}
};
