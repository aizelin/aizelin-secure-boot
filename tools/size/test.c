#include <stdio.h>
#include <string.h>
#include <stdint.h>
int ed25519_verify(const uint8_t*, uint64_t, const uint8_t*, uint8_t*);
static int unhex(uint8_t*o,const char*s){int n=0;for(;s[0];s+=2){unsigned v;sscanf(s,"%2x",&v);o[n++]=v;}return n;}
int main(void){
  uint8_t sm[200],pk[32],buf[200];
  unhex(pk,"3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c");
  int n=unhex(sm,"92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c0072");
  int a=ed25519_verify(sm,n,pk,buf); sm[n-1]=0x73; int b=ed25519_verify(sm,n,pk,buf);
  printf("bon=%d (0 attendu) mauvais=%d (-1 attendu)\n",a,b); return !(a==0&&b==-1);}
