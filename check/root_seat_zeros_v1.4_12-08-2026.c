// Root seats opening with zeros: for bases r = 2..12 and every block p < LIM (p not closing r),
// print p when p^2 closes r^(p-1) - 1 (the root seat over r shares two digits with r).
// Exact integers: p^2 < 2^64, products in unsigned __int128.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m){ return (uint64_t)((u128)a*b % m); }
static uint64_t powmod(uint64_t b, uint64_t e, uint64_t m){ uint64_t r=1%m; b%=m; while(e){ if(e&1) r=mulmod(r,b,m); b=mulmod(b,b,m); e>>=1;} return r; }
int main(int argc, char**argv){
  uint64_t LIM = strtoull(argv[1],0,10);
  char *comp = calloc(LIM,1);
  for(uint64_t i=2;i*i<LIM;i++) if(!comp[i]) for(uint64_t j=i*i;j<LIM;j+=i) comp[j]=1;
  for(int r=2;r<=12;r++){
    printf("base %d:", r);
    for(uint64_t p=3;p<LIM;p+=2) if(!comp[p] && r%p){
      uint64_t m=p*p; if(powmod(r,p-1,m)==1) printf(" %llu",(unsigned long long)p);
    }
    printf("\n"); fflush(stdout);
  }
  return 0;
}
