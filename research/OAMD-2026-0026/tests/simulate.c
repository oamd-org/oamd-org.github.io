/* Direct simulation of p(eps): 2e9 samples of four uniform points on [-1,1].
   xoshiro256** generator with a fixed seed. Compile: cc -O2 simulate.c -lm   (about 30 s) */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
static uint64_t s[4] = {1, 2, 3, 4};
static inline uint64_t rotl(uint64_t x, int k) { return x << k | x >> (64 - k); }
static inline double uniform(void) {
  uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
  s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
  return (r >> 11) * 0x1p-52 - 1;
}
int main(void) {
  const double eps[3] = {0.05, 0.02, 0.01};
  const long n = 2000000000L;
  long hit[3] = {0};
  for (int i = 0; i < 99; i++) uniform();
  for (long i = 0; i < n; i++) {
    double a = uniform(), b = uniform(), c = uniform(), d = uniform();
    double m = fabs(a + b + c + d) / 4, q;
    if (m > 0.025) continue;
    q = fabs((a * a + b * b + c * c + d * d) / 4 - 1 / 3.0); if (q > m) m = q;
    q = fabs(a * a * a + b * b * b + c * c * c + d * d * d) / 4; if (q > m) m = q;
    for (int j = 0; j < 3; j++) hit[j] += m <= eps[j] / 2;
  }
  for (int j = 0; j < 3; j++) {
    double p = hit[j] / (double)n;
    printf("eps %.2f  hits %ld  p = %.4e  standard error %.1e\n", eps[j], hit[j], p, sqrt(p / n));
  }
}
