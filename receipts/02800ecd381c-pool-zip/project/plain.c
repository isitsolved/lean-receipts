int printf(const char*,...);
typedef struct {int p,n;} C;
C steps[21]; int row[20],col[20],taken[20],M=(1<<20)-1;
#define EACH(x,a) for(int x=(a);x;x&=x-1)
#define BIT(x) ((x)&-(x))
int tt,ff;
int up(int t,int f,int k,int goal,int sign){
 for(;;){
 if(t&f)return 1;
 int old=t|f;
 for(int h=0;h<4;h++){
 int m=t&(0x11111<<h);if(m){if(m&(m-1))return 1; f|=(0x11111<<h)^m;}}
 for(int i=0;i<5;i++){
 int m=(15<<(4*i))&~f;if(!m)return 1;if(!(m&(m-1)))t|=m;}
 for(int i=0;i<k;i++){
 C c=steps[i];if(c.p&t||c.n&f)continue;
 int u=(c.p|c.n)&~(t|f);if(!u)return 1;
 if(!(u&(u-1))){t|=c.p&u;f|=c.n&u;}}
 if(t&f)return 1;
 if((t|f)==old){tt=t;ff=f;return !!((sign?t:f)&goal);}
 }}
C pool[19]={{32,1025},{0,8193},{0,131073},{16384,1},{0,1},{16,1026},{0,4098},{0,65538},{16384,2},{0,2},{16,516},{0,4100},{0,65540},{8192,4},{0,4},{16,520},{0,4104},{0,65544},{8192,8}};
int omissions,base,seen; long long trials=0;
int grow(int k,int mask){
 int prev;do{prev=k;for(int i=0;i<19;i++)if(!(mask>>i&1)&&up(pool[i].n,pool[i].p,k,0,0)){
 steps[k++]=pool[i];mask|=1<<i;}}while(k!=prev);
 seen=mask;return k;}
int search(int p,int n,int pa,int na){
 if(up(n,p,base,0,0)){
 EACH(b,n|p){int v=BIT(b);if(up(n&~v,p&~v,base,0,0))return 0;}
 trials++;
 steps[base]=(C){p,n};
 int k=grow(base+1,omissions);
 if(up(0,0,k,0,0)){printf("witness p=%d n=%d\n",p,n);return 1;}
 return 0;}
 EACH(b,pa|na){
 int v=BIT(b),j=__builtin_ctz(v),rest=~(2*v-1);
 if(pa&v){if(search(p|v,n,pa&rest,na&rest))return 1;}
 else if(search(p,n|v,pa&rest,na&rest))return 1;
 }return 0;}
int repair(int a,int b){
 base=grow(0,(1<<a)|(1<<b));omissions=seen;
 if(up(0,0,base,0,0))return 1;
 for(int i=0;i<=19;i++){
 if(omissions>>i&1)continue;
 C c=i==19?(C){0,0}:pool[i];
 if(up(c.n,c.p,base,0,0))return 1;
 int t=tt,f=ff;
 EACH(bits,M&~(t|f)){
 int v=BIT(bits),colv=col[__builtin_ctz(v)];
 if(search(v,0,f,t)||search(0,v,f,t))return 1;}
 }return 0;}
int main(){
 for(int i=0;i<20;i++)col[i]=0x11111<<(i%4);
 int count=0;
 for(int i=0;i<19;i++)for(int j=0;j<i;j++)if(repair(i,j)){printf("pair %d %d\n",i+1,j+1);count++;}
 printf("possible %d trials %lld\n",count,trials);
}

