// Exact Exhaustive & Meet-in-the-Middle Search Engine for Erdos Problem #307
// Problem: Do there exist finite sets of primes P, Q such that
//          (sum_{p in P} 1/p) * (sum_{q in Q} 1/q) = 1 ?
//
// Exact Algebraic & Analytic Foundations:
//   1. Fundamental Duality: D_P = prod P, A(P) = D_P * S(P), D_Q = prod Q, B(Q) = D_Q * S(Q).
//      Since gcd(A(P), D_P) = gcd(B(Q), D_Q) = 1 always:
//        S(P) * S(Q) = 1  <=>  A(P) = D_Q AND B(Q) = D_P.
//      Hence P intersect Q = empty, A(P) and B(Q) are squarefree, and Q = primeFactors(A(P)).
//   2. Exact q^2-Duality: for every prime q | A(P), A(P) == q * D_P (mod q^2).
//      Proof: B(Q) = sum_{r in Q} D_Q/r == D_Q/q (mod q) => D_P == A(P)/q (mod q).
//   3. Exact AM-GM Primorial Lower Bound:
//      Since S(P) * S(Q) = 1 and S(P) != 1, AM-GM gives S(P U Q) = S(P) + S(Q) > 2.
//      Verified in exact u512 rational arithmetic: sum_{i=1}^{58} 1/p_i < 2 < sum_{i=1}^{59} 1/p_i
//      (p_59 = 277). Hence |P| + |Q| >= 59 and D_P * D_Q = D_P^2 * S(P) >= 277#.
//   4. Exact Tail Bound U(B, R): after dividing out all prime factors <= B of A(P), leaving
//      cofactor R, S(Q \ Q_<=B) <= sum of reciprocals of smallest consecutive primes > B
//      whose product is <= R.
//   5. Exact O(1) Completions from disjoint (P0, Q0) with K = D_P0*D_Q0 - A(P0)*B(Q0) > 0:
//      - 1-prime completion of Q0: u/v = 1/S(P0) - S(Q0) has u = 1, v prime.
//      - 2-prime completion of Q0: u^2 - 4v = s^2, (u +- s)/2 distinct primes.
//      - 1+1 split completion (P0 U {p}, Q0 U {q}):
//          p = (D_P0 * B(Q0) + D_Q0^2) / K,  q = (D_Q0 * A(P0) + D_P0^2) / K.

#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

__extension__ using u128 = unsigned __int128;

// ============================================================================
// 1. Exact Fixed-Width Unsigned Multi-Precision Integer Uint<N> (64*N bits)
// ============================================================================
template <size_t N>
struct Uint {
    uint64_t w[N];

    constexpr Uint() : w{} {}
    constexpr Uint(uint64_t v) : w{} { w[0] = v; }
    static constexpr Uint from_u128(u128 v) {
        Uint r;
        r.w[0] = static_cast<uint64_t>(v);
        if constexpr (N > 1) r.w[1] = static_cast<uint64_t>(v >> 64);
        return r;
    }
    template <size_t M>
    static constexpr Uint from_smaller(const Uint<M>& x) {
        static_assert(M <= N);
        Uint r;
        for (size_t i = 0; i < M; ++i) r.w[i] = x.w[i];
        return r;
    }

    static Uint from_dec(const std::string& s) {
        Uint r(0);
        for (char c : s) {
            if (c >= '0' && c <= '9') {
                r = r.mul_u64(10) + Uint(static_cast<uint64_t>(c - '0'));
            }
        }
        return r;
    }

    bool is_zero() const {
        for (size_t i = 0; i < N; ++i) if (w[i]) return false;
        return true;
    }
    bool is_one() const {
        if (w[0] != 1) return false;
        for (size_t i = 1; i < N; ++i) if (w[i]) return false;
        return true;
    }
    bool is_even() const { return (w[0] & 1ULL) == 0; }
    bool fits_u64() const {
        for (size_t i = 1; i < N; ++i) if (w[i]) return false;
        return true;
    }
    bool fits_u128() const {
        for (size_t i = 2; i < N; ++i) if (w[i]) return false;
        return true;
    }
    uint64_t to_u64() const { return w[0]; }
    u128 to_u128() const {
        if constexpr (N == 1) return w[0];
        else return (static_cast<u128>(w[1]) << 64) | w[0];
    }

    int bitlen() const {
        for (int i = static_cast<int>(N) - 1; i >= 0; --i) {
            if (w[i]) return i * 64 + (64 - __builtin_clzll(w[i]));
        }
        return 0;
    }
    int ctz() const {
        for (size_t i = 0; i < N; ++i) {
            if (w[i]) return static_cast<int>(i * 64 + __builtin_ctzll(w[i]));
        }
        return static_cast<int>(N * 64);
    }
    bool get_bit(int b) const {
        int wi = b >> 6;
        if (wi < 0 || wi >= static_cast<int>(N)) return false;
        return ((w[wi] >> (b & 63)) & 1ULL) != 0;
    }
    void set_bit(int b) {
        int wi = b >> 6;
        if (wi >= 0 && wi < static_cast<int>(N)) w[wi] |= (1ULL << (b & 63));
    }

    bool operator==(const Uint& o) const {
        for (size_t i = 0; i < N; ++i) if (w[i] != o.w[i]) return false;
        return true;
    }
    bool operator!=(const Uint& o) const { return !(*this == o); }
    bool operator<(const Uint& o) const {
        for (int i = static_cast<int>(N) - 1; i >= 0; --i) {
            if (w[i] != o.w[i]) return w[i] < o.w[i];
        }
        return false;
    }
    bool operator<=(const Uint& o) const { return !(o < *this); }
    bool operator>(const Uint& o) const { return o < *this; }
    bool operator>=(const Uint& o) const { return !(*this < o); }

    Uint operator+(const Uint& o) const {
        Uint r;
        u128 carry = 0;
        for (size_t i = 0; i < N; ++i) {
            u128 s = static_cast<u128>(w[i]) + o.w[i] + carry;
            r.w[i] = static_cast<uint64_t>(s);
            carry = s >> 64;
        }
        return r;
    }
    Uint& operator+=(const Uint& o) { *this = *this + o; return *this; }

    Uint operator-(const Uint& o) const {
        Uint r;
        uint64_t borrow = 0;
        for (size_t i = 0; i < N; ++i) {
            uint64_t a = w[i];
            uint64_t b = o.w[i];
            uint64_t sub1 = a - b;
            uint64_t b1 = (a < b) ? 1 : 0;
            uint64_t sub2 = sub1 - borrow;
            uint64_t b2 = (sub1 < borrow) ? 1 : 0;
            r.w[i] = sub2;
            borrow = b1 | b2;
        }
        return r;
    }
    Uint& operator-=(const Uint& o) { *this = *this - o; return *this; }

    Uint operator<<(int shift) const {
        Uint r;
        if (shift <= 0) return *this;
        if (shift >= static_cast<int>(N * 64)) return r;
        int ws = shift >> 6;
        int bs = shift & 63;
        for (int i = static_cast<int>(N) - 1; i >= ws; --i) {
            uint64_t v = w[i - ws] << bs;
            if (bs && i - ws - 1 >= 0) v |= (w[i - ws - 1] >> (64 - bs));
            r.w[i] = v;
        }
        return r;
    }
    Uint operator>>(int shift) const {
        Uint r;
        if (shift <= 0) return *this;
        if (shift >= static_cast<int>(N * 64)) return r;
        int ws = shift >> 6;
        int bs = shift & 63;
        for (size_t i = 0; i + ws < N; ++i) {
            uint64_t v = w[i + ws] >> bs;
            if (bs && i + ws + 1 < N) v |= (w[i + ws + 1] << (64 - bs));
            r.w[i] = v;
        }
        return r;
    }

    Uint mul_u64(uint64_t m) const {
        Uint r;
        u128 carry = 0;
        for (size_t i = 0; i < N; ++i) {
            u128 p = static_cast<u128>(w[i]) * m + carry;
            r.w[i] = static_cast<uint64_t>(p);
            carry = p >> 64;
        }
        return r;
    }

    Uint operator*(const Uint& o) const {
        Uint r;
        for (size_t i = 0; i < N; ++i) {
            if (!w[i]) continue;
            u128 carry = 0;
            for (size_t j = 0; i + j < N; ++j) {
                u128 cur = static_cast<u128>(w[i]) * o.w[j] + r.w[i + j] + carry;
                r.w[i + j] = static_cast<uint64_t>(cur);
                carry = cur >> 64;
            }
        }
        return r;
    }

    std::pair<Uint, uint64_t> divmod_u64(uint64_t d) const {
        Uint q;
        u128 rem = 0;
        for (int i = static_cast<int>(N) - 1; i >= 0; --i) {
            u128 cur = (rem << 64) | w[i];
            q.w[i] = static_cast<uint64_t>(cur / d);
            rem = cur % d;
        }
        return {q, static_cast<uint64_t>(rem)};
    }

    uint64_t mod_u64(uint64_t d) const {
        u128 rem = 0;
        for (int i = static_cast<int>(N) - 1; i >= 0; --i) {
            rem = ((rem << 64) | w[i]) % d;
        }
        return static_cast<uint64_t>(rem);
    }

    static std::pair<Uint, Uint> divmod(const Uint& a, const Uint& b) {
        if (b.is_zero()) {
            std::cerr << "FATAL: division by zero\n";
            std::abort();
        }
        if (a < b) return {Uint(0), a};
        if (b.fits_u64()) {
            auto [q, r] = a.divmod_u64(b.to_u64());
            return {q, Uint(r)};
        }
        if (a.fits_u128() && b.fits_u128()) {
            u128 au = a.to_u128(), bu = b.to_u128();
            return {from_u128(au / bu), from_u128(au % bu)};
        }
        Uint q(0), r(0);
        int bl = a.bitlen();
        for (int i = bl - 1; i >= 0; --i) {
            r = r << 1;
            if (a.get_bit(i)) r.w[0] |= 1ULL;
            if (r >= b) {
                r -= b;
                q.set_bit(i);
            }
        }
        return {q, r};
    }

    Uint operator/(const Uint& o) const { return divmod(*this, o).first; }
    Uint operator%(const Uint& o) const { return divmod(*this, o).second; }

    static Uint gcd(Uint a, Uint b) {
        if (a.is_zero()) return b;
        if (b.is_zero()) return a;
        if (a.fits_u64() && b.fits_u64()) {
            return Uint(std::gcd(a.to_u64(), b.to_u64()));
        }
        int shift = std::min(a.ctz(), b.ctz());
        a = a >> a.ctz();
        while (!b.is_zero()) {
            b = b >> b.ctz();
            if (a > b) std::swap(a, b);
            b -= a;
        }
        return a << shift;
    }

    static Uint isqrt(const Uint& n) {
        if (n.is_zero()) return Uint(0);
        if (n.fits_u64()) {
            uint64_t v = n.to_u64();
            uint64_t r = static_cast<uint64_t>(std::sqrt(static_cast<long double>(v)));
            while (static_cast<u128>(r + 1) * (r + 1) <= v) ++r;
            while (static_cast<u128>(r) * r > v) --r;
            return Uint(r);
        }
        int bl = n.bitlen();
        Uint x(0);
        x.set_bit((bl + 1) / 2);
        while (true) {
            Uint q = n / x;
            Uint nxt = (x + q) >> 1;
            if (nxt >= x) break;
            x = nxt;
        }
        return x;
    }

    long double to_long_double() const {
        long double res = 0.0L;
        constexpr long double TWO64 = 18446744073709551616.0L;
        for (int i = static_cast<int>(N) - 1; i >= 0; --i) {
            res = res * TWO64 + static_cast<long double>(w[i]);
        }
        return res;
    }

    std::string to_string() const {
        if (is_zero()) return "0";
        Uint tmp = *this;
        std::vector<uint64_t> chunks;
        constexpr uint64_t BASE = 1000000000000000000ULL; // 10^18
        while (!tmp.is_zero()) {
            auto [q, r] = tmp.divmod_u64(BASE);
            chunks.push_back(r);
            tmp = q;
        }
        std::ostringstream oss;
        oss << chunks.back();
        for (int i = static_cast<int>(chunks.size()) - 2; i >= 0; --i) {
            oss << std::setw(18) << std::setfill('0') << chunks[i];
        }
        return oss.str();
    }
};

using u256 = Uint<4>;
using u512 = Uint<8>;

static inline u512 mul_wide(const u256& a, const u256& b) {
    u512 r;
    for (size_t i = 0; i < 4; ++i) {
        if (!a.w[i]) continue;
        u128 carry = 0;
        for (size_t j = 0; j < 4; ++j) {
            u128 cur = static_cast<u128>(a.w[i]) * b.w[j] + r.w[i + j] + carry;
            r.w[i + j] = static_cast<uint64_t>(cur);
            carry = cur >> 64;
        }
        size_t k = i + 4;
        while (carry && k < 8) {
            u128 cur = static_cast<u128>(r.w[k]) + carry;
            r.w[k] = static_cast<uint64_t>(cur);
            carry = cur >> 64;
            ++k;
        }
    }
    return r;
}

static inline u256 mul_mod_u256(const u256& a, const u256& b, const u256& mod) {
    if (mod.fits_u64()) {
        uint64_t m = mod.to_u64();
        return u256(static_cast<uint64_t>((static_cast<u128>(a.mod_u64(m)) * b.mod_u64(m)) % m));
    }
    u512 prod = mul_wide(a, b);
    u512 m512 = u512::from_smaller(mod);
    u512 rem = prod % m512;
    u256 out;
    for (size_t i = 0; i < 4; ++i) out.w[i] = rem.w[i];
    return out;
}

static inline u256 add_mod_u256(const u256& a, const u256& b, const u256& mod) {
    u256 diff = mod - a;
    if (b >= diff) return b - diff;
    return a + b;
}

static inline u256 pow_mod_u256(u256 base, u256 exp, const u256& mod) {
    u256 res(1);
    base = base % mod;
    while (!exp.is_zero()) {
        if (!exp.is_even()) res = mul_mod_u256(res, base, mod);
        base = mul_mod_u256(base, base, mod);
        exp = exp >> 1;
    }
    return res;
}

// ============================================================================
// 2. Deterministic Primality & Exact Pollard-Rho Factorization
// ============================================================================
static inline uint64_t mul_mod_u64(uint64_t a, uint64_t b, uint64_t m) {
    return static_cast<uint64_t>((static_cast<u128>(a) * b) % m);
}

static inline uint64_t pow_mod_u64(uint64_t a, uint64_t d, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (d) {
        if (d & 1) r = mul_mod_u64(r, a, m);
        a = mul_mod_u64(a, a, m);
        d >>= 1;
    }
    return r;
}

static bool is_prime_u64(uint64_t n) {
    if (n < 2) return false;
    static constexpr uint64_t small_p[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (uint64_t p : small_p) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    if (n < 41ULL * 41ULL) return true;
    uint64_t d = n - 1;
    int s = __builtin_ctzll(d);
    d >>= s;
    static constexpr uint64_t bases[] = {
        2, 325, 9375, 28178, 450775, 9780504, 1795265022
    };
    for (uint64_t a : bases) {
        if (a % n == 0) continue;
        uint64_t x = pow_mod_u64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod_u64(x, x, n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

static bool is_prime_u256(const u256& n) {
    if (n.fits_u64()) return is_prime_u64(n.to_u64());
    if (n.is_even()) return false;
    static constexpr uint64_t bases25[] = {
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97
    };
    for (uint64_t p : bases25) {
        if (n.mod_u64(p) == 0) return false;
    }
    u256 n_minus_1 = n - u256(1);
    int s = n_minus_1.ctz();
    u256 d = n_minus_1 >> s;
    for (uint64_t a : bases25) {
        u256 x = pow_mod_u256(u256(a), d, n);
        if (x.is_one() || x == n_minus_1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod_u256(x, x, n);
            if (x == n_minus_1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

static uint64_t pollard_rho_u64(uint64_t n) {
    if ((n & 1ULL) == 0) return 2;
    if (n % 3 == 0) return 3;
    for (uint64_t c = 1; c < n; ++c) {
        uint64_t x = 2, y = 2, ys = 2, d = 1;
        auto f = [&](uint64_t v) -> uint64_t {
            uint64_t sq = mul_mod_u64(v, v, n);
            sq += c;
            if (sq >= n) sq -= n;
            return sq;
        };
        uint64_t r = 1, m = 128;
        uint64_t q = 1;
        while (d == 1) {
            x = y;
            for (uint64_t i = 0; i < r; ++i) y = f(y);
            uint64_t k = 0;
            while (k < r && d == 1) {
                ys = y;
                uint64_t lim = std::min(m, r - k);
                for (uint64_t i = 0; i < lim; ++i) {
                    y = f(y);
                    uint64_t diff = x > y ? x - y : y - x;
                    q = mul_mod_u64(q, diff, n);
                    if (q == 0) break;
                }
                d = std::gcd(q, n);
                k += m;
            }
            r <<= 1;
        }
        if (d == n) {
            d = 1;
            while (d == 1) {
                ys = f(ys);
                uint64_t diff = x > ys ? x - ys : ys - x;
                d = std::gcd(diff, n);
            }
        }
        if (d > 1 && d < n) return d;
    }
    return n;
}

static u256 pollard_rho_u256(const u256& n) {
    if (n.fits_u64()) return u256(pollard_rho_u64(n.to_u64()));
    if (n.is_even()) return u256(2);
    u256 sq = u256::isqrt(n);
    if (sq * sq == n) return sq;
    for (uint64_t c = 1; c <= 64; ++c) {
        u256 x(2), y(2), ys(2), d(1), q(1), cu(c);
        auto f = [&](const u256& v) -> u256 {
            return add_mod_u256(mul_mod_u256(v, v, n), cu, n);
        };
        uint64_t r = 1, m = 64;
        while (d.is_one()) {
            x = y;
            for (uint64_t i = 0; i < r; ++i) y = f(y);
            uint64_t k = 0;
            while (k < r && d.is_one()) {
                ys = y;
                uint64_t lim = std::min(m, r - k);
                for (uint64_t i = 0; i < lim; ++i) {
                    y = f(y);
                    u256 diff = (x > y) ? (x - y) : (y - x);
                    q = mul_mod_u256(q, diff, n);
                    if (q.is_zero()) break;
                }
                d = u256::gcd(q, n);
                k += m;
            }
            r <<= 1;
        }
        if (d == n) {
            d = u256(1);
            while (d.is_one()) {
                ys = f(ys);
                u256 diff = (x > ys) ? (x - ys) : (ys - x);
                d = u256::gcd(diff, n);
            }
        }
        if (d > u256(1) && d < n) return d;
    }
    return n;
}

static void factor_u64_rec(uint64_t n, std::vector<uint64_t>& out) {
    if (n <= 1) return;
    if (is_prime_u64(n)) {
        out.push_back(n);
        return;
    }
    uint64_t d = pollard_rho_u64(n);
    factor_u64_rec(d, out);
    factor_u64_rec(n / d, out);
}

static bool factor_squarefree_u64(uint64_t n, std::vector<uint64_t>& out) {
    out.clear();
    if (n == 0) return false;
    if (n == 1) return true;
    static constexpr uint64_t sp[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47};
    for (uint64_t p : sp) {
        if (n % p == 0) {
            n /= p;
            if (n % p == 0) return false;
            out.push_back(p);
        }
    }
    if (n > 1) {
        uint64_t r = static_cast<uint64_t>(std::sqrt(static_cast<long double>(n)));
        if (static_cast<u128>(r) * r == n || static_cast<u128>(r + 1) * (r + 1) == n) return false;
        std::vector<uint64_t> rem;
        factor_u64_rec(n, rem);
        std::sort(rem.begin(), rem.end());
        for (size_t i = 0; i < rem.size(); ++i) {
            if (i > 0 && rem[i] == rem[i - 1]) return false;
            out.push_back(rem[i]);
        }
    }
    std::sort(out.begin(), out.end());
    for (size_t i = 1; i < out.size(); ++i) {
        if (out[i] == out[i - 1]) return false;
    }
    return true;
}

static void factor_u256_rec(const u256& n, std::vector<u256>& out) {
    if (n <= u256(1)) return;
    if (n.fits_u64()) {
        std::vector<uint64_t> sub;
        factor_u64_rec(n.to_u64(), sub);
        for (uint64_t p : sub) out.push_back(u256(p));
        return;
    }
    if (is_prime_u256(n)) {
        out.push_back(n);
        return;
    }
    u256 d = pollard_rho_u256(n);
    factor_u256_rec(d, out);
    factor_u256_rec(n / d, out);
}

static bool factor_squarefree_u256(u256 n, std::vector<u256>& out) {
    out.clear();
    if (n.is_zero()) return false;
    if (n.is_one()) return true;
    u256 sq = u256::isqrt(n);
    if (sq * sq == n) return false;
    std::vector<u256> rem;
    factor_u256_rec(n, rem);
    std::sort(rem.begin(), rem.end());
    for (size_t i = 1; i < rem.size(); ++i) {
        if (rem[i] == rem[i - 1]) return false;
    }
    out = std::move(rem);
    return true;
}

// ============================================================================
// 3. Prime Sieve & Exact Upper-Bound Tables U(B, R)
// ============================================================================
static std::vector<uint64_t> sieve_primes(uint64_t limit) {
    std::vector<uint8_t> is_comp(limit + 1, 0);
    std::vector<uint64_t> primes;
    for (uint64_t i = 2; i <= limit; ++i) {
        if (!is_comp[i]) {
            primes.push_back(i);
            if (i * i <= limit) {
                for (uint64_t j = i * i; j <= limit; j += i) is_comp[j] = 1;
            }
        }
    }
    return primes;
}

static std::vector<double> build_U_table(
    const std::vector<uint64_t>& all_primes,
    uint64_t min_prime_exclusive,
    uint64_t excl_mask_small,
    int max_bits = 256
) {
    std::vector<uint64_t> cand;
    for (uint64_t p : all_primes) {
        if (p <= min_prime_exclusive) continue;
        if ((excl_mask_small & 1) && p == 2) continue;
        if ((excl_mask_small & 2) && p == 3) continue;
        cand.push_back(p);
    }
    std::vector<double> table(max_bits + 1, 0.0);
    for (int b = 0; b <= max_bits; ++b) {
        long double log_lim = static_cast<long double>(b) + 1e-6L;
        long double log_acc = 0.0L;
        long double recip_acc = 0.0L;
        for (uint64_t p : cand) {
            long double lp = std::log2(static_cast<long double>(p));
            if (log_acc + lp <= log_lim) {
                log_acc += lp;
                recip_acc += 1.0L / static_cast<long double>(p);
            } else {
                break;
            }
        }
        table[b] = static_cast<double>(recip_acc + 1e-11L);
    }
    return table;
}

static double compute_U_excl_log(
    const std::vector<uint64_t>& all_primes,
    const std::vector<uint64_t>& excl,
    long double log2_B_max
) {
    long double log_acc = 0.0L;
    long double recip_acc = 0.0L;
    long double lim = log2_B_max + 1e-6L;
    for (uint64_t p : all_primes) {
        bool skip = false;
        for (uint64_t e : excl) {
            if (p == e) { skip = true; break; }
        }
        if (skip) continue;
        long double lp = std::log2(static_cast<long double>(p));
        if (log_acc + lp <= lim) {
            log_acc += lp;
            recip_acc += 1.0L / static_cast<long double>(p);
        } else {
            break;
        }
    }
    return static_cast<double>(recip_acc + 1e-10L);
}

// ============================================================================
// 4. Exact Rational Helpers & Near-Miss Record
// ============================================================================
static std::pair<u256, u256> compute_A_D(const std::vector<u256>& S) {
    u256 D(1), A(0);
    for (const u256& p : S) {
        A = A * p + D;
        D = D * p;
    }
    return {A, D};
}

static std::pair<u256, u256> compute_A_D_u64(const std::vector<uint64_t>& S) {
    u256 D(1), A(0);
    for (uint64_t p : S) {
        A = A.mul_u64(p) + D;
        D = D.mul_u64(p);
    }
    return {A, D};
}

struct NearMiss {
    std::vector<std::string> P;
    std::vector<std::string> Q;
    std::string A_P;
    std::string D_P;
    std::string B_Q;
    std::string D_Q;
    bool A_P_equals_D_Q = false;
    double abs_error = 1.0;
    std::string error_num;
    std::string error_den;
    std::string regime;
};

static NearMiss make_near_miss(
    const std::vector<u256>& P,
    const std::vector<u256>& Q,
    const std::string& regime
) {
    auto [AP, DP] = compute_A_D(P);
    auto [BQ, DQ] = compute_A_D(Q);
    u512 lhs = mul_wide(AP, BQ);
    u512 rhs = mul_wide(DP, DQ);
    u512 diff = (lhs >= rhs) ? (lhs - rhs) : (rhs - lhs);
    u512 g = u512::gcd(diff, rhs);
    u512 en = diff / g;
    u512 ed = rhs / g;
    long double err_ld = en.to_long_double() / ed.to_long_double();

    NearMiss nm;
    for (const auto& p : P) nm.P.push_back(p.to_string());
    for (const auto& q : Q) nm.Q.push_back(q.to_string());
    nm.A_P = AP.to_string();
    nm.D_P = DP.to_string();
    nm.B_Q = BQ.to_string();
    nm.D_Q = DQ.to_string();
    nm.A_P_equals_D_Q = (AP == DQ);
    nm.abs_error = static_cast<double>(err_ld);
    nm.error_num = en.to_string();
    nm.error_den = ed.to_string();
    nm.regime = regime;
    return nm;
}

static bool check_exact_solution_u256(
    const std::vector<u256>& P,
    const std::vector<u256>& Q
) {
    if (P.empty() || Q.empty()) return false;
    auto [AP, DP] = compute_A_D(P);
    auto [BQ, DQ] = compute_A_D(Q);
    return (AP == DQ && BQ == DP);
}

// ============================================================================
// 5. Shared Stage-1 / Stage-2 / Stage-3 Exact Verification Pipeline
// ============================================================================
static constexpr uint64_t M1_MOD =
    4ULL * 9ULL * 25ULL * 49ULL * 121ULL * 169ULL * 289ULL * 361ULL * 529ULL;
static constexpr uint64_t STAGE1_PRIMES[9] = {2, 3, 5, 7, 11, 13, 17, 19, 23};
static constexpr uint64_t STAGE1_SQ[9]     = {4, 9, 25, 49, 121, 169, 289, 361, 529};
static constexpr double   STAGE1_INV[9]    = {
    1.0/2.0, 1.0/3.0, 1.0/5.0, 1.0/7.0, 1.0/11.0, 1.0/13.0, 1.0/17.0, 1.0/19.0, 1.0/23.0
};
static constexpr double   STAGE1_LOG2[9]   = {
    1.0, 1.584962500721156, 2.321928094887362, 2.807354922057604,
    3.459431618637297, 3.700439718141092, 4.087462841250339,
    4.247927513443585, 4.523561956057013
};

struct PipelineTables {
    std::vector<uint64_t> all_primes;
    std::vector<uint64_t> stage2_primes; // primes in [29, 1009]
    std::vector<double> U_all[4];
    std::vector<double> U_after_23;
    std::vector<double> U_after_1009;
    double log2_277_primorial = 0.0;     // exact lower bound on log2(277#)
    static constexpr uint64_t B2_MAX = 1009;

    PipelineTables() {
        all_primes = sieve_primes(105000);
        for (uint64_t p : all_primes) {
            if (p >= 29 && p <= B2_MAX) stage2_primes.push_back(p);
        }
        for (uint64_t m = 0; m < 4; ++m) {
            U_all[m] = build_U_table(all_primes, 1, m, 256);
        }
        U_after_23 = build_U_table(all_primes, 23, 0, 256);
        U_after_1009 = build_U_table(all_primes, B2_MAX, 0, 256);
        // Compute log2(277#) from first 59 primes (verified in self-test!)
        long double l59 = 0.0L;
        for (int i = 0; i < 59; ++i) l59 += std::log2(static_cast<long double>(all_primes[i]));
        log2_277_primorial = static_cast<double>(l59);
    }
};

static inline bool stage1_filter(
    uint64_t a1, uint64_t d1,
    double S_approx, double log2A_hi,
    const std::vector<double>& U_after_23,
    uint32_t& div_mask_out
) {
    double S_small = 0.0;
    double log_small = 0.0;
    uint32_t dmask = 0;

    if ((a1 & 1ULL) == 0) {
        if ((a1 & 3ULL) == 0) return false;
        if ((d1 & 1ULL) == 0) return false;
        S_small += 0.5;
        log_small += 1.0;
        dmask |= 1u;
    }
    for (int i = 1; i < 9; ++i) {
        uint64_t q = STAGE1_PRIMES[i];
        uint64_t r = a1 % STAGE1_SQ[i];
        if (r % q == 0) {
            uint64_t expected = q * (d1 % q);
            if (r != expected) return false;
            S_small += STAGE1_INV[i];
            log_small += STAGE1_LOG2[i];
            dmask |= (1u << i);
        }
    }
    double target = 1.0 / S_approx;
    if (S_small > target + 1e-8) return false;
    int rem_bits = static_cast<int>(std::ceil(log2A_hi - log_small));
    if (rem_bits < 0) rem_bits = 0;
    if (rem_bits > 256) rem_bits = 256;
    if (S_small + U_after_23[rem_bits] < target - 1e-8) return false;
    div_mask_out = dmask;
    return true;
}

enum class VerifyStatus {
    REJECTED_STAGE2_DUALITY,
    REJECTED_STAGE2_BOUND,
    REJECTED_STAGE3_REMAINDER,
    REJECTED_STAGE3_NON_SF,
    REJECTED_STAGE3_MISMATCH,
    EXACT_SOLUTION
};

static VerifyStatus verify_exact_dual_pair(
    const u256& A,
    const u256& D,
    uint32_t stage1_dmask,
    const PipelineTables& tbl,
    std::vector<u256>& Y_out,
    uint64_t& stage3_hits
) {
    Y_out.clear();
    u256 R = A;
    double target = static_cast<double>(D.to_long_double() / A.to_long_double());
    double S_small = 0.0;

    for (int i = 0; i < 9; ++i) {
        if (stage1_dmask & (1u << i)) {
            uint64_t q = STAGE1_PRIMES[i];
            auto [nq, rem] = R.divmod_u64(q);
            if (rem != 0) return VerifyStatus::REJECTED_STAGE2_DUALITY;
            if (nq.mod_u64(q) == 0) return VerifyStatus::REJECTED_STAGE2_DUALITY;
            if (A.mod_u64(q * q) != q * D.mod_u64(q)) return VerifyStatus::REJECTED_STAGE2_DUALITY;
            R = nq;
            Y_out.push_back(u256(q));
            S_small += STAGE1_INV[i];
        }
    }

    for (uint64_t q : tbl.stage2_primes) {
        if (R.is_one()) break;
        if (R.mod_u64(q) == 0) {
            auto [nq, rem] = R.divmod_u64(q);
            (void)rem;
            if (nq.mod_u64(q) == 0) return VerifyStatus::REJECTED_STAGE2_DUALITY;
            if (A.mod_u64(q * q) != q * D.mod_u64(q)) return VerifyStatus::REJECTED_STAGE2_DUALITY;
            R = nq;
            Y_out.push_back(u256(q));
            S_small += 1.0 / static_cast<double>(q);
            if (S_small > target + 1e-8) return VerifyStatus::REJECTED_STAGE2_BOUND;
        }
    }

    if (R.is_one()) {
        u256 B(0);
        for (const u256& q : Y_out) B += (A / q);
        return (B == D) ? VerifyStatus::EXACT_SOLUTION : VerifyStatus::REJECTED_STAGE3_MISMATCH;
    }

    int rbits = R.bitlen();
    if (rbits > 256) rbits = 256;
    if (S_small + tbl.U_after_1009[rbits] < target - 1e-8) {
        return VerifyStatus::REJECTED_STAGE2_BOUND;
    }

    ++stage3_hits;

    u256 D_s = A / R;
    u256 B_s(0);
    for (const u256& q : Y_out) B_s += (D_s / q);
    u256 RBs = R * B_s;
    if (RBs >= D) return VerifyStatus::REJECTED_STAGE3_REMAINDER;
    u256 num = D - RBs;
    u256 g = u256::gcd(num, A);
    u256 u = num / g;
    u256 v = A / g;

    if (v != R) return VerifyStatus::REJECTED_STAGE3_REMAINDER;

    if (u.is_one()) {
        if (is_prime_u256(R)) {
            Y_out.push_back(R);
            u256 B(0);
            for (const u256& q : Y_out) B += (A / q);
            return (B == D) ? VerifyStatus::EXACT_SOLUTION : VerifyStatus::REJECTED_STAGE3_MISMATCH;
        }
        return VerifyStatus::REJECTED_STAGE3_REMAINDER;
    }

    u512 u2 = mul_wide(u, u);
    u512 fourR = u512::from_smaller(R) << 2;
    if (u2 > fourR) {
        u512 delta = u2 - fourR;
        u512 s = u512::isqrt(delta);
        if (s * s == delta && !s.is_zero()) {
            u512 u5 = u512::from_smaller(u);
            if (u5 > s && ((u5 - s).is_even())) {
                u512 r1_5 = (u5 - s) >> 1;
                u512 r2_5 = (u5 + s) >> 1;
                if (r1_5.bitlen() <= 256 && r2_5.bitlen() <= 256) {
                    u256 r1, r2;
                    for (int i = 0; i < 4; ++i) { r1.w[i] = r1_5.w[i]; r2.w[i] = r2_5.w[i]; }
                    if (r1 > u256(PipelineTables::B2_MAX) && r1 < r2 &&
                        r1 * r2 == R && is_prime_u256(r1) && is_prime_u256(r2)) {
                        Y_out.push_back(r1);
                        Y_out.push_back(r2);
                        u256 B(0);
                        for (const u256& q : Y_out) B += (A / q);
                        return (B == D) ? VerifyStatus::EXACT_SOLUTION
                                        : VerifyStatus::REJECTED_STAGE3_MISMATCH;
                    }
                }
            }
        }
    }

    u256 L = (R / u) + u256(1);
    if (L < u256(PipelineTables::B2_MAX + 1)) L = u256(PipelineTables::B2_MAX + 1);
    u512 L2 = mul_wide(L, L);
    if (L2.bitlen() > 256) return VerifyStatus::REJECTED_STAGE3_REMAINDER;
    u256 L2_256;
    for (int i = 0; i < 4; ++i) L2_256.w[i] = L2.w[i];
    u512 L3 = mul_wide(L2_256, L);
    if (L3 >= u512::from_smaller(R)) {
        return VerifyStatus::REJECTED_STAGE3_REMAINDER;
    }

    if (is_prime_u256(R)) return VerifyStatus::REJECTED_STAGE3_REMAINDER;

    std::vector<u256> rem_factors;
    if (!factor_squarefree_u256(R, rem_factors)) {
        return VerifyStatus::REJECTED_STAGE3_NON_SF;
    }
    for (const u256& r : rem_factors) Y_out.push_back(r);
    std::sort(Y_out.begin(), Y_out.end());
    u256 B(0);
    for (const u256& q : Y_out) B += (A / q);
    return (B == D) ? VerifyStatus::EXACT_SOLUTION : VerifyStatus::REJECTED_STAGE3_MISMATCH;
}

// ============================================================================
// 6. Exact 1-Prime, 2-Prime, and 1+1 Split Completion Solvers
// ============================================================================
static bool check_1prime_completion(const u256& u, const u256& v, u256& q_out) {
    if (!u.is_one()) return false;
    if (v <= u256(1)) return false;
    if (!is_prime_u256(v)) return false;
    q_out = v;
    return true;
}

static bool check_2prime_completion(const u256& u, const u256& v, u256& q1_out, u256& q2_out) {
    if (u <= u256(4) || v <= u256(5)) return false;
    u512 u2 = mul_wide(u, u);
    u512 fourv = u512::from_smaller(v) << 2;
    if (u2 <= fourv) return false;
    u512 delta = u2 - fourv;
    u512 s = u512::isqrt(delta);
    if (s * s != delta || s.is_zero()) return false;
    u512 u5 = u512::from_smaller(u);
    if (u5 <= s || !((u5 - s).is_even())) return false;
    u512 r1_5 = (u5 - s) >> 1;
    u512 r2_5 = (u5 + s) >> 1;
    if (r1_5.bitlen() > 256 || r2_5.bitlen() > 256) return false;
    u256 r1, r2;
    for (int i = 0; i < 4; ++i) { r1.w[i] = r1_5.w[i]; r2.w[i] = r2_5.w[i]; }
    if (r1 < u256(2) || r1 >= r2) return false;
    if (r1 * r2 != v) return false;
    if (!is_prime_u256(r1) || !is_prime_u256(r2)) return false;
    q1_out = r1;
    q2_out = r2;
    return true;
}

// Exact O(1) 1+1 split completion from (A0, D0) and (B0, E0) with K = D0*E0 - A0*B0 > 0:
//   p = (D0 * B0 + E0^2) / K,  q = (E0 * A0 + D0^2) / K
// Returns true iff both p and q are exact integers, distinct primes, and fit in u256.
static bool check_1plus1_split_completion(
    const u256& A0, const u256& D0,
    const u256& B0, const u256& E0,
    u256& p_out, u256& q_out
) {
    // Overflow guard: require inputs <= 250 bits so all u512 products fit with zero overflow
    if (A0.bitlen() > 250 || D0.bitlen() > 250 || B0.bitlen() > 250 || E0.bitlen() > 250) {
        return false;
    }
    u512 D0E0 = mul_wide(D0, E0);
    u512 A0B0 = mul_wide(A0, B0);
    if (D0E0 <= A0B0) return false;
    u512 K = D0E0 - A0B0;

    u512 num_p = mul_wide(D0, B0) + mul_wide(E0, E0);
    auto [p5, rp] = u512::divmod(num_p, K);
    if (!rp.is_zero() || p5.bitlen() > 256) return false;

    u512 num_q = mul_wide(E0, A0) + mul_wide(D0, D0);
    auto [q5, rq] = u512::divmod(num_q, K);
    if (!rq.is_zero() || q5.bitlen() > 256) return false;

    u256 p, q;
    for (int i = 0; i < 4; ++i) { p.w[i] = p5.w[i]; q.w[i] = q5.w[i]; }
    if (p < u256(2) || q < u256(2) || p == q) return false;
    if (!is_prime_u256(p) || !is_prime_u256(q)) return false;
    p_out = p;
    q_out = q;
    return true;
}

// ============================================================================
// 7. Mandatory Positive Control Suite (--self-test)
// ============================================================================
struct SelfTestResult {
    bool all_passed = false;
    bool arithmetic_and_factoring_ok = false;
    bool am_gm_primorial_bound_ok = false;
    bool relaxed_target_regimeA_ok = false;
    bool relaxed_target_regimeB_ok = false;
    bool relaxed_target_regimeC_ok = false;
    bool barbeau_semiprime_identity_ok = false;
    bool q2_duality_pipeline_ok = false;
    std::string summary;
};

static uint64_t mod_inv_u64(uint64_t a, uint64_t m) {
    int64_t t = 0, newt = 1;
    int64_t r = static_cast<int64_t>(m), newr = static_cast<int64_t>(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += static_cast<int64_t>(m);
    return static_cast<uint64_t>(t);
}

static SelfTestResult run_self_test(const PipelineTables& tbl) {
    SelfTestResult res;

    // Test 1: Exact u256/u512 arithmetic, Carmichael rejection, Pollard-Rho & squarefree
    bool t1 = true;
    {
        const uint64_t carmichaels[] = {
            561ULL, 1105ULL, 1729ULL, 2465ULL, 2821ULL, 6601ULL,
            341550071728321ULL, 3825123056546413051ULL
        };
        for (uint64_t c : carmichaels) {
            if (is_prime_u64(c)) t1 = false;
            if (is_prime_u256(u256(c))) t1 = false;
        }
        if (!is_prime_u64(18446744073709551557ULL)) t1 = false;
        u256 p100 = u256::from_dec("1267650600228229401496703205653");
        if (!is_prime_u256(p100)) t1 = false;
        u256 p100_sq = p100 * p100;
        if (is_prime_u256(p100_sq)) t1 = false;

        std::vector<u256> fs;
        if (factor_squarefree_u256(p100_sq, fs)) t1 = false;
        u256 q1 = u256(1000000007ULL);
        u256 q2 = u256(1000000009ULL);
        u256 q3 = u256(4294967311ULL);
        u256 prod3 = q1 * q2 * q3;
        if (!factor_squarefree_u256(prod3, fs) || fs.size() != 3 ||
            fs[0] != q1 || fs[1] != q2 || fs[2] != q3) t1 = false;
        if (u256::gcd(q1 * q2, q2 * q3) != q2) t1 = false;
        if (u256::isqrt(p100_sq) != p100) t1 = false;
        if (u256::isqrt(p100_sq - u256(1)) != p100 - u256(1)) t1 = false;
    }
    res.arithmetic_and_factoring_ok = t1;

    // Test 2: Exact u512 proof of AM-GM threshold: sum_{i=1}^{58} 1/p_i < 2 < sum_{i=1}^{59} 1/p_i
    bool t_amgm = false;
    {
        u512 A58(0), D58(1);
        for (int i = 0; i < 58; ++i) {
            uint64_t p = tbl.all_primes[i];
            A58 = A58.mul_u64(p) + D58;
            D58 = D58.mul_u64(p);
        }
        uint64_t p59 = tbl.all_primes[58]; // 277
        u512 A59 = A58.mul_u64(p59) + D58;
        u512 D59 = D58.mul_u64(p59);
        t_amgm = (p59 == 277ULL) && (A58 < (D58 << 1)) && (A59 > (D59 << 1)) &&
                 (D59.bitlen() == 376);
    }
    res.am_gm_primorial_bound_ok = t_amgm;

    // Test 3: Relaxed-target Regime A rediscovery
    bool t2 = false;
    {
        bool found_a = false, found_b = false;
        const uint64_t p12[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
        for (uint32_t mask = 1; mask < (1u << 12); ++mask) {
            if (__builtin_popcount(mask) < 2) continue;
            std::vector<uint64_t> P;
            for (int i = 0; i < 12; ++i) if (mask & (1u << i)) P.push_back(p12[i]);
            auto [AP, DP] = compute_A_D_u64(P);
            std::vector<u256> Q;
            if (!factor_squarefree_u256(AP, Q)) continue;
            auto [BQ, DQ] = compute_A_D(Q);
            if (BQ.mul_u64(105) == DP.mul_u64(16)) {
                if (P == std::vector<uint64_t>({2, 3, 5, 7}) &&
                    Q == std::vector<u256>({u256(13), u256(19)})) found_a = true;
            }
            if (BQ.mul_u64(11) == DP.mul_u64(2)) {
                if (P == std::vector<uint64_t>({2, 3, 5, 11}) &&
                    Q == std::vector<u256>({u256(7), u256(53)})) found_b = true;
            }
        }
        t2 = found_a && found_b;
    }
    res.relaxed_target_regimeA_ok = t2;

    // Test 4: Relaxed-target Regime B rediscovery
    bool t3 = false;
    {
        bool found_q1 = false, found_q2 = false, rejected_sq = true;
        auto ps = sieve_primes(60);
        for (size_t i = 0; i < ps.size(); ++i) {
            for (size_t j = i + 1; j < ps.size(); ++j) {
                uint64_t q1 = ps[i], q2 = ps[j];
                uint64_t BQ = q1 + q2, DQ = q1 * q2;
                std::vector<uint64_t> P;
                if (!factor_squarefree_u64(BQ, P)) continue;
                if (q1 == 5 && q2 == 7) rejected_sq = false;
                auto [AP, DP] = compute_A_D_u64(P);
                if (AP.mul_u64(3) == u256(DQ) && q1 == 3 && q2 == 7 &&
                    P == std::vector<uint64_t>({2, 5})) found_q1 = true;
                if (AP.mul_u64(161) == u256(DQ).mul_u64(31) && q1 == 7 && q2 == 23 &&
                    P == std::vector<uint64_t>({2, 3, 5})) found_q2 = true;
            }
        }
        t3 = found_q1 && found_q2 && rejected_sq;
    }
    res.relaxed_target_regimeB_ok = t3;

    // Test 5: Regime C 1-prime, 2-prime, AND 1+1 split completion positive controls
    bool t4 = false;
    {
        u256 q_out, q1_out, q2_out, p_out;
        bool ok_1p = check_1prime_completion(u256(1), u256(19), q_out) && (q_out == u256(19));
        bool ok_2p = check_2prime_completion(u256(32), u256(247), q1_out, q2_out) &&
                     (q1_out == u256(13) && q2_out == u256(19));
        u256 big_p1 = u256(1000000007ULL);
        u256 big_p2 = u256::from_dec("1267650600228229401496703205653");
        bool ok_big = check_2prime_completion(big_p1 + big_p2, big_p1 * big_p2, q1_out, q2_out) &&
                      (q1_out == big_p1 && q2_out == big_p2);

        // Exact synthetic 1+1 split system: E0*(p*q - 1) = A0*p^2 + B0*q, D0 = E0*q - A0*p
        uint64_t sp = 1000003ULL, sq = 1000033ULL;
        u256 E0(1000000007ULL);
        u256 R = E0 * (u256(sp) * u256(sq) - u256(1));
        // Choose A0 < E0*sq/sp such that A0*sp^2 == R (mod sq)
        uint64_t p2_mod_q = mul_mod_u64(sp % sq, sp % sq, sq);
        uint64_t R_mod_q = R.mod_u64(sq);
        uint64_t A0_mod_q = mul_mod_u64(R_mod_q, mod_inv_u64(p2_mod_q, sq), sq);
        // Set A0 = A0_mod_q + 500 * sq (well below E0*sq/sp ~ 10^9)
        u256 A0 = u256(A0_mod_q) + u256(500ULL) * u256(sq);
        u256 B0 = (R - A0 * u256(sp) * u256(sp)) / u256(sq);
        u256 D0 = E0 * u256(sq) - A0 * u256(sp);
        bool ok_1p1 = check_1plus1_split_completion(A0, D0, B0, E0, p_out, q_out) &&
                      (p_out == u256(sp) && q_out == u256(sq));

        t4 = ok_1p && ok_2p && ok_big && ok_1p1;
    }
    res.relaxed_target_regimeC_ok = t4;

    // Test 6: Exact 57-term Barbeau-style squarefree semiprime Egyptian fraction identity
    bool t5 = false;
    {
        const uint64_t barbeau_57[57] = {
            6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 51, 55, 57, 62, 65, 69,
            77, 82, 87, 93, 95, 106, 115, 119, 122, 123, 129, 133, 134, 141, 143,
            145, 155, 159, 161, 183, 187, 203, 235, 253, 265, 287, 299, 319, 335,
            377, 469, 473, 517, 559, 583, 611, 671, 737, 871
        };
        bool all_sp = true;
        u256 num(0), den(1);
        for (int i = 0; i < 57; ++i) {
            if (i > 0 && barbeau_57[i] <= barbeau_57[i - 1]) all_sp = false;
            std::vector<uint64_t> fs;
            if (!factor_squarefree_u64(barbeau_57[i], fs) || fs.size() != 2) all_sp = false;
            uint64_t n = barbeau_57[i];
            u256 g = u256::gcd(den, u256(n));
            uint64_t n_red = n / g.to_u64();
            u256 den_red = den / g;
            num = num.mul_u64(n_red) + den_red;
            den = den.mul_u64(n_red);
            u256 g2 = u256::gcd(num, den);
            num = num / g2;
            den = den / g2;
        }
        t5 = all_sp && num.is_one() && den.is_one();
    }
    res.barbeau_semiprime_identity_ok = t5;

    // Test 7: Live Production Stage-1 / Stage-2 / Stage-3 q^2-Duality Pipeline Positive Control
    bool t6 = true;
    {
        const std::vector<std::vector<uint64_t>> synth_Ys = {
            {3, 5, 7, 11, 13, 17, 19},
            {2, 5, 11, 37, 1009, 1000003},
            {3, 5, 7, 11, 1000000007ULL, 1000000009ULL},
            {3, 5, 7, 13, 1013, 1019, 1021}
        };
        for (const auto& Y_in : synth_Ys) {
            auto [BY, DY] = compute_A_D_u64(Y_in);
            u256 A = DY, D = BY;
            uint64_t a1 = A.mod_u64(M1_MOD);
            uint64_t d1 = D.mod_u64(M1_MOD);
            double S_approx = static_cast<double>(A.to_long_double() / D.to_long_double());
            double log2A_hi = std::log2(static_cast<double>(A.to_long_double())) + 1e-4;
            uint32_t dmask = 0;
            if (!stage1_filter(a1, d1, S_approx, log2A_hi, tbl.U_after_23, dmask)) {
                t6 = false;
                break;
            }
            std::vector<u256> Y_found;
            uint64_t s3_hits = 0;
            auto st = verify_exact_dual_pair(A, D, dmask, tbl, Y_found, s3_hits);
            if (st != VerifyStatus::EXACT_SOLUTION || Y_found.size() != Y_in.size()) {
                t6 = false;
                break;
            }
            for (size_t i = 0; i < Y_in.size(); ++i) {
                if (Y_found[i] != u256(Y_in[i])) t6 = false;
            }
        }
    }
    res.q2_duality_pipeline_ok = t6;

    res.all_passed = t1 && t_amgm && t2 && t3 && t4 && t5 && t6;
    std::ostringstream oss;
    oss << "arithmetic_factoring=" << (t1 ? "PASS" : "FAIL")
        << " am_gm_u512=" << (t_amgm ? "PASS" : "FAIL")
        << " regimeA_relaxed=" << (t2 ? "PASS" : "FAIL")
        << " regimeB_relaxed=" << (t3 ? "PASS" : "FAIL")
        << " regimeC_1p_2p_1p1=" << (t4 ? "PASS" : "FAIL")
        << " barbeau_57_semiprimes=" << (t5 ? "PASS" : "FAIL")
        << " q2_duality_pipeline=" << (t6 ? "PASS" : "FAIL");
    res.summary = oss.str();
    return res;
}

// ============================================================================
// 8. Regime A1: Exhaustive Small Prime Subsets (Descending DFS + Exact AM-GM + q^2-Duality)
// ============================================================================
struct RegimeA1Result {
    int N_primes = 0;
    uint64_t max_prime = 0;
    uint64_t total_subsets_covered = 0; // 2^N - N - 1
    uint64_t pruned_by_am_gm = 0;
    uint64_t leaves_surviving_am_gm = 0;
    uint64_t passed_global_bound = 0;
    uint64_t passed_stage1_q2_and_U23 = 0;
    uint64_t passed_stage2_q2_and_U1009 = 0;
    uint64_t solutions_found = 0;
    double elapsed_seconds = 0.0;
    std::vector<NearMiss> exact_solutions;
};

static RegimeA1Result run_regime_A1(
    int N, int num_threads, const PipelineTables& tbl, bool use_amgm = true
) {
    auto t0 = std::chrono::steady_clock::now();
    RegimeA1Result res;
    res.N_primes = N;
    assert(N >= 12 && N <= 43); // 191# < 2^250 -> fits in u256 with 5+ bits headroom!
    std::vector<uint64_t> P(tbl.all_primes.begin(), tbl.all_primes.begin() + N);
    res.max_prime = P.back();
    res.total_subsets_covered = (1ULL << N) - static_cast<uint64_t>(N) - 1ULL;

    // Order DFS from largest prime P[N-1] down to P[0] for maximum AM-GM pruning!
    // P_ord[k] = P[N - 1 - k]
    std::vector<uint64_t> P_ord(N);
    std::vector<double> invP(N), log2P(N), remS(N + 1, 0.0), remLog2(N + 1, 0.0);
    for (int k = 0; k < N; ++k) {
        P_ord[k] = P[N - 1 - k];
        invP[k] = 1.0 / static_cast<double>(P_ord[k]);
        log2P[k] = std::log2(static_cast<double>(P_ord[k]));
    }
    for (int k = N - 1; k >= 0; --k) {
        remS[k] = remS[k + 1] + invP[k];
        remLog2[k] = remLog2[k + 1] + log2P[k];
    }
    const double AMGM_THRESH = tbl.log2_277_primorial - 1e-4; // 375.18867...
    const double S_total_N = remS[0];
    const std::vector<double> U_after_pN = build_U_table(tbl.all_primes, P.back(), 0, 256);

    const int SPLIT_K = std::min(12, N - 2);
    const uint32_t NUM_TASKS = 1u << SPLIT_K;
    std::atomic<uint32_t> next_task{0};

    struct ThreadStats {
        uint64_t pruned_amgm = 0;
        uint64_t leaves = 0;
        uint64_t passed_global = 0;
        uint64_t passed_s1 = 0;
        uint64_t passed_s2 = 0;
        uint64_t sols = 0;
        std::vector<NearMiss> solutions;
    };
    std::vector<ThreadStats> tstats(num_threads);

    auto worker = [&](int tid) {
        auto& st = tstats[tid];
        std::vector<u256> Y_buf;
        Y_buf.reserve(64);

        auto dfs = [&](auto&& self, int idx, uint64_t mask_ord, int pop,
                       double S, double log2D, uint64_t a1, uint64_t d1) -> void {
            if (idx < N) {
                double S_max = S + remS[idx];
                double log2D_max = log2D + remLog2[idx];
                if (use_amgm) {
                    // Exact AM-GM: D_X * D_Y = D_X^2 * S(X) >= 277#
                    if (S_max <= 0.0 || 2.0 * log2D_max + std::log2(S_max) < AMGM_THRESH) {
                        st.pruned_amgm += (1ULL << (N - idx));
                        return;
                    }
                } else if (S_max > 0.0) {
                    double log2A_max = log2D_max + std::log2(S_max) + 1e-4;
                    int mbits = std::min(256, std::max(0, static_cast<int>(std::ceil(log2A_max))));
                    if (S_max * tbl.U_all[0][mbits] < 1.0 - 1e-8) {
                        st.pruned_amgm += (1ULL << (N - idx));
                        return;
                    }
                }

                // Branch 1 first (include), then Branch 0 (exclude)
                uint64_t p = P_ord[idx];
                uint64_t na1 = (a1 * p + d1) % M1_MOD;
                uint64_t nd1 = (d1 * p) % M1_MOD;
                self(self, idx + 1, mask_ord | (1ULL << idx), pop + 1,
                     S + invP[idx], log2D + log2P[idx], na1, nd1);
                self(self, idx + 1, mask_ord, pop, S, log2D, a1, d1);
                return;
            }

            if (pop < 2) return;
            if (use_amgm && (2.0 * log2D + std::log2(S) < AMGM_THRESH)) {
                ++st.pruned_amgm;
                return;
            }
            ++st.leaves;

            // Exact disjoint-tail bound: since X cap Y = empty,
            // S(Y) <= (S_total_N - S(X)) + U(p_N, 2^abits), so
            // S(X) + 1/S(X) <= S_total_N + U(p_N, 2^abits)!
            double log2A_hi = log2D + std::log2(S) + 1e-4;
            int abits = std::min(256, std::max(0, static_cast<int>(std::ceil(log2A_hi))));
            if (S + (1.0 / S) > S_total_N + U_after_pN[abits] + 1e-8) return;

            // Extract whether 2 (ord idx N-1) and 3 (ord idx N-2) are in X
            uint64_t excl23 = (((mask_ord >> (N - 1)) & 1ULL)) |
                              (((mask_ord >> (N - 2)) & 1ULL) << 1);
            if (S * tbl.U_all[excl23][abits] < 1.0 - 1e-8) return;
            ++st.passed_global;

            uint32_t dmask = 0;
            if (!stage1_filter(a1, d1, S, log2A_hi, tbl.U_after_23, dmask)) return;
            ++st.passed_s1;

            // Construct exact u256 (A, D)
            u256 A(0), D(1);
            std::vector<u256> X_vec;
            X_vec.reserve(pop);
            for (int k = N - 1; k >= 0; --k) { // ascending order of primes!
                if (mask_ord & (1ULL << k)) {
                    uint64_t p = P_ord[k];
                    A = A.mul_u64(p) + D;
                    D = D.mul_u64(p);
                    X_vec.push_back(u256(p));
                }
            }

            auto status = verify_exact_dual_pair(A, D, dmask, tbl, Y_buf, st.passed_s2);
            if (status == VerifyStatus::EXACT_SOLUTION) {
                ++st.sols;
                st.solutions.push_back(make_near_miss(X_vec, Y_buf, "regime_A_exhaustive"));
            }
        };

        while (true) {
            uint32_t task = next_task.fetch_add(1, std::memory_order_relaxed);
            if (task >= NUM_TASKS) break;
            uint64_t mask_ord = task;
            int pop = __builtin_popcount(task);
            double S = 0.0, log2D = 0.0;
            uint64_t a1 = 0, d1 = 1;
            for (int k = 0; k < SPLIT_K; ++k) {
                if (task & (1u << k)) {
                    uint64_t p = P_ord[k];
                    S += invP[k];
                    log2D += log2P[k];
                    a1 = (a1 * p + d1) % M1_MOD;
                    d1 = (d1 * p) % M1_MOD;
                }
            }
            dfs(dfs, SPLIT_K, mask_ord, pop, S, log2D, a1, d1);
        }
    };

    std::vector<std::thread> threads;
    for (int t = 0; t < num_threads; ++t) threads.emplace_back(worker, t);
    for (auto& th : threads) th.join();

    for (const auto& st : tstats) {
        res.pruned_by_am_gm += st.pruned_amgm;
        res.leaves_surviving_am_gm += st.leaves;
        res.passed_global_bound += st.passed_global;
        res.passed_stage1_q2_and_U23 += st.passed_s1;
        res.passed_stage2_q2_and_U1009 += st.passed_s2;
        res.solutions_found += st.sols;
        for (const auto& sol : st.solutions) res.exact_solutions.push_back(sol);
    }

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_seconds = std::chrono::duration<double>(t1 - t0).count();
    return res;
}

// ============================================================================
// 9. Regime A2: Exact Squarefree & 2-Cycle Telemetry (N = 16 & N = 19)
// ============================================================================
struct RegimeA2Result {
    int N_telemetry = 0;
    uint64_t max_prime_telemetry = 0;
    uint64_t total_subsets_telemetry = 0;
    uint64_t squarefree_A_count = 0;
    uint64_t exact_2cycles_found = 0;
    double max_product_achieved = 0.0;
    double elapsed_seconds = 0.0;
    std::vector<NearMiss> top_squarefree_dual_pairs;
};

static RegimeA2Result run_regime_A2(int N_tel, int num_threads, const PipelineTables& tbl) {
    auto t0 = std::chrono::steady_clock::now();
    RegimeA2Result res;
    res.N_telemetry = N_tel;
    res.max_prime_telemetry = tbl.all_primes[N_tel - 1];
    res.total_subsets_telemetry = (1ULL << N_tel) - static_cast<uint64_t>(N_tel) - 1ULL;

    std::vector<uint64_t> P(tbl.all_primes.begin(), tbl.all_primes.begin() + N_tel);
    const uint32_t total = 1u << N_tel;
    std::atomic<uint32_t> next_block{0};
    const uint32_t BLOCK = 512;

    struct TelThread {
        uint64_t sf = 0;
        uint64_t cyc = 0;
        double max_prod = 0.0;
        std::vector<NearMiss> best;
    };
    std::vector<TelThread> tdata(num_threads);

    auto worker = [&](int tid) {
        auto& td = tdata[tid];
        std::vector<u256> Q, X_vec;
        while (true) {
            uint32_t start = next_block.fetch_add(BLOCK, std::memory_order_relaxed);
            if (start >= total) break;
            uint32_t end = std::min(total, start + BLOCK);
            for (uint32_t mask = start; mask < end; ++mask) {
                if (__builtin_popcount(mask) < 2) continue;
                u256 A(0), D(1);
                X_vec.clear();
                for (int i = 0; i < N_tel; ++i) {
                    if (mask & (1u << i)) {
                        A = A.mul_u64(P[i]) + D;
                        D = D.mul_u64(P[i]);
                        X_vec.push_back(u256(P[i]));
                    }
                }
                uint64_t a1 = A.mod_u64(M1_MOD);
                bool sq_hit = false;
                for (int i = 0; i < 9; ++i) {
                    if (a1 % STAGE1_SQ[i] == 0) { sq_hit = true; break; }
                }
                if (sq_hit) continue;
                if (factor_squarefree_u256(A, Q)) {
                    ++td.sf;
                    u256 B(0);
                    for (const u256& q : Q) B += (A / q);
                    if (B == D) ++td.cyc;
                    // Product S(X)*S(Q) = B / D (since A == D_Q)
                    double prod = static_cast<double>(B.to_long_double() / D.to_long_double());
                    if (prod > td.max_prod) td.max_prod = prod;
                    double err = std::abs(prod - 1.0);
                    if (td.best.size() < 20 || err < td.best.back().abs_error) {
                        td.best.push_back(make_near_miss(X_vec, Q, "regime_A_telemetry_N" + std::to_string(N_tel)));
                        std::sort(td.best.begin(), td.best.end(),
                                  [](const NearMiss& a, const NearMiss& b) { return a.abs_error < b.abs_error; });
                        if (td.best.size() > 20) td.best.resize(20);
                    }
                }
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < num_threads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    std::vector<NearMiss> all_best;
    for (auto& td : tdata) {
        res.squarefree_A_count += td.sf;
        res.exact_2cycles_found += td.cyc;
        if (td.max_prod > res.max_product_achieved) res.max_product_achieved = td.max_prod;
        for (auto& nm : td.best) all_best.push_back(std::move(nm));
    }
    std::sort(all_best.begin(), all_best.end(),
              [](const NearMiss& a, const NearMiss& b) { return a.abs_error < b.abs_error; });
    if (all_best.size() > 15) all_best.resize(15);
    res.top_squarefree_dual_pairs = std::move(all_best);

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_seconds = std::chrono::duration<double>(t1 - t0).count();
    return res;
}

// ============================================================================
// 10. Regime B: Exhaustive Small-|Q| Sweeps (|Q| = 2..8)
// ============================================================================
struct SmallQSweepStat {
    int k = 0;
    uint64_t prime_bound = 0;
    uint64_t num_primes = 0;
    double total_tuples_in_box = 0.0;
    uint64_t candidates_surviving_U_bound = 0;
    uint64_t passed_q2_duality = 0;
    uint64_t solutions_found = 0;
    double elapsed_seconds = 0.0;
    std::string analytic_note;
    std::vector<NearMiss> exact_solutions;
};

static double nCr_double(uint64_t n, int k) {
    if (static_cast<uint64_t>(k) > n) return 0.0;
    double r = 1.0;
    for (int i = 1; i <= k; ++i) r = r * static_cast<double>(n - k + i) / static_cast<double>(i);
    return r;
}

static SmallQSweepStat run_regime_B_k(
    int k, uint64_t L, const PipelineTables& tbl, const std::string& note
) {
    auto t0 = std::chrono::steady_clock::now();
    SmallQSweepStat st;
    st.k = k;
    st.prime_bound = L;
    st.analytic_note = note;

    std::vector<uint64_t> primes;
    for (uint64_t p : tbl.all_primes) {
        if (p <= L) primes.push_back(p);
        else break;
    }
    st.num_primes = primes.size();
    st.total_tuples_in_box = nCr_double(primes.size(), k);
    std::vector<double> invP(primes.size()), log2P(primes.size());
    for (size_t i = 0; i < primes.size(); ++i) {
        invP[i] = 1.0 / static_cast<double>(primes[i]);
        log2P[i] = std::log2(static_cast<double>(primes[i]));
    }
    const long double log2L = std::log2(static_cast<long double>(L));
    const long double log2k = std::log2(static_cast<long double>(k));

    std::vector<uint64_t> cur;
    cur.reserve(k);

    auto test_leaf = [&](const std::vector<uint64_t>& Q, double SQ, double log2DQ) {
        long double log2B_hi = static_cast<long double>(log2DQ) + std::log2(static_cast<long double>(SQ)) + 1e-4L;
        double U_ex = compute_U_excl_log(tbl.all_primes, Q, log2B_hi);
        if (SQ * U_ex < 1.0 - 1e-8) return;
        ++st.candidates_surviving_U_bound;

        auto [BQ, DQ] = compute_A_D_u64(Q);
        uint64_t b1 = BQ.mod_u64(M1_MOD);
        uint64_t d1 = DQ.mod_u64(M1_MOD);
        for (int i = 0; i < 9; ++i) {
            uint64_t p = STAGE1_PRIMES[i];
            uint64_t r = b1 % STAGE1_SQ[i];
            if (r == 0) return;
            if (r % p == 0 && r != p * (d1 % p)) return;
        }
        ++st.passed_q2_duality;

        std::vector<u256> P_vec;
        if (BQ.fits_u64()) {
            std::vector<uint64_t> P64;
            if (!factor_squarefree_u64(BQ.to_u64(), P64)) return;
            for (uint64_t p : P64) P_vec.push_back(u256(p));
        } else {
            if (!factor_squarefree_u256(BQ, P_vec)) return;
        }
        u256 AP(0);
        for (const u256& p : P_vec) AP += (BQ / p);
        if (AP == DQ) {
            ++st.solutions_found;
            std::vector<u256> Q_u256;
            for (uint64_t q : Q) Q_u256.push_back(u256(q));
            st.exact_solutions.push_back(make_near_miss(P_vec, Q_u256, "regime_B_Q" + std::to_string(k)));
        }
    };

    auto rec = [&](auto&& self, int depth, size_t start_idx, double SQ, double log2DQ) -> void {
        int rem = k - depth;
        if (rem == 0) {
            test_leaf(cur, SQ, log2DQ);
            return;
        }
        if (start_idx + static_cast<size_t>(rem) > primes.size()) return;

        double S_max = SQ;
        for (int j = 0; j < rem; ++j) S_max += invP[start_idx + j];
        long double log2DQ_max = static_cast<long double>(log2DQ) + static_cast<long double>(rem) * log2L;
        long double log2B_max = log2DQ_max + std::log2(static_cast<long double>(S_max)) + 1e-4L;
        long double log2B_box = log2k + static_cast<long double>(k - 1) * log2L;
        if (log2B_box < log2B_max) log2B_max = log2B_box;

        double U_ex = compute_U_excl_log(tbl.all_primes, cur, log2B_max);
        if (S_max * U_ex < 1.0 - 1e-8) return;

        for (size_t i = start_idx; i + static_cast<size_t>(rem) <= primes.size(); ++i) {
            double S_hi_i = SQ;
            for (int j = 0; j < rem; ++j) S_hi_i += invP[i + j];
            if (S_hi_i * U_ex < 1.0 - 1e-8) break;
            cur.push_back(primes[i]);
            self(self, depth + 1, i + 1, SQ + invP[i], log2DQ + log2P[i]);
            cur.pop_back();
        }
    };

    rec(rec, 0, 0, 0.0, 0.0);
    auto t1 = std::chrono::steady_clock::now();
    st.elapsed_seconds = std::chrono::duration<double>(t1 - t0).count();
    return st;
}

// ============================================================================
// 11. Regime C: Meet-in-the-Middle mod M^2 + Saddle-Point 1+1 / 1p / 2p Completions
// ============================================================================
struct RegimeCResult {
    uint64_t mitm_cores_tested = 0;
    uint64_t mitm_subsets_covered = 0;
    uint64_t mitm_q2_congruence_hits = 0;
    uint64_t saddle_balanced_pairs_tested = 0;
    uint64_t direct_pairs_tested = 0;
    uint64_t one_prime_completions_found = 0;
    uint64_t two_prime_completions_found = 0;
    uint64_t one_plus_one_completions_found = 0;
    uint64_t full_solutions_found = 0;
    double elapsed_seconds = 0.0;
    std::vector<NearMiss> exact_solutions;
    std::vector<NearMiss> closest_completions;
};

static uint64_t compute_crt_q2_target(const std::vector<uint64_t>& Q0, uint64_t& M2_out) {
    u128 M2 = 1;
    for (uint64_t q : Q0) M2 *= static_cast<u128>(q) * q;
    assert(M2 < (static_cast<u128>(1) << 63));
    M2_out = static_cast<uint64_t>(M2);
    u128 T = 0;
    for (uint64_t q : Q0) {
        uint64_t q2 = q * q;
        uint64_t Mi = M2_out / q2;
        uint64_t inv = mod_inv_u64(Mi, q2);
        u128 term = (static_cast<u128>(q) * inv % q2) * Mi;
        T = (T + term) % M2_out;
    }
    return static_cast<uint64_t>(T);
}

static RegimeCResult run_regime_C(const PipelineTables& tbl) {
    auto t0 = std::chrono::steady_clock::now();
    RegimeCResult res;

    // ------------------------------------------------------------------
    // C1: Meet-in-the-Middle mod M^2 = prod_{q in Q0} q^2
    //     Includes @nt-theorist's top balanced splits of {2..29} & high-prime pools!
    // ------------------------------------------------------------------
    struct CoreConfig {
        std::vector<uint64_t> P_base;
        std::vector<uint64_t> Q0;
        int pool_start_idx;
        int L_size;
        int R_size;
    };

    const std::vector<CoreConfig> configs = {
        // @nt-theorist's Top-3 balanced splits of {2..29} (low, mid, and high prime pools!)
        {{2, 7, 13, 19},         {3, 5, 11, 17, 23, 29}, 10, 15, 15},
        {{2, 11, 13, 17, 23},    {3, 5, 7, 19, 29},      10, 15, 15},
        {{2, 7, 19, 23, 29},     {3, 5, 11, 13, 17},     10, 15, 15},
        {{2, 7, 13, 19},         {3, 5, 11, 17, 23, 29}, 28, 15, 15},
        {{2, 11, 13, 17, 23},    {3, 5, 7, 19, 29},      28, 15, 15},
        {{2, 7, 19, 23, 29},     {3, 5, 11, 13, 17},     28, 15, 15},
        {{2, 7, 13, 19},         {3, 5, 11, 17, 23, 29}, 45, 15, 15},
        {{2, 11, 13, 17, 23},    {3, 5, 7, 19, 29},      45, 15, 15},
        {{2, 7, 19, 23, 29},     {3, 5, 11, 13, 17},     45, 15, 15},
        // Dense odd cores & shifted prime windows up to p_100 = 541
        {{2},                    {3, 5, 7, 11, 13},       6, 15, 15},
        {{2},                    {3, 5, 7, 11, 17},       7, 15, 15},
        {{2},                    {3, 5, 7, 11, 19},       8, 15, 15},
        {{2, 3},                 {5, 7, 11, 13},          6, 15, 15},
        {{2, 3},                 {5, 7, 11, 17},          7, 15, 15},
        {{2, 3},                 {5, 7, 13, 17},          7, 15, 15},
        {{2, 5},                 {3, 7, 11, 13},          6, 15, 15},
        {{2, 7},                 {3, 5, 11, 13},          6, 15, 15},
        {{2, 3, 5},              {7, 11, 13, 17},         7, 15, 15},
        {{2, 3, 7},              {5, 11, 13, 17},         7, 15, 15},
        {{3, 5, 7},              {2, 11, 13, 17},         7, 15, 15},
        {{3, 5, 7, 11},          {2, 13, 17, 19},         8, 15, 15},
        {{2, 7, 13, 19, 31, 37}, {3, 5, 11, 17, 23, 29}, 16, 15, 15},
        {{2, 11, 13, 17, 23, 31},{3, 5, 7, 19, 29},      16, 15, 15},
        {{2, 7, 19, 23, 29, 31}, {3, 5, 11, 13, 17},     16, 15, 15},
        {{2, 5, 13, 17, 29, 37}, {3, 7, 11, 19, 23},     16, 15, 15},
        {{2, 7, 13, 19, 31, 41, 47, 53}, {3, 5, 11, 17, 23, 29}, 24, 15, 15},
        {{2, 11, 13, 17, 23, 31, 37, 43}, {3, 5, 7, 19, 29},     24, 15, 15},
        {{2, 7, 19, 23, 29, 31, 37, 41},  {3, 5, 11, 13, 17},    24, 15, 15}
    };

    for (const auto& cfg : configs) {
        ++res.mitm_cores_tested;
        uint64_t M2 = 1;
        uint64_t target_mod = compute_crt_q2_target(cfg.Q0, M2);

        std::vector<uint64_t> pool;
        auto is_used = [&](uint64_t p) {
            for (uint64_t x : cfg.P_base) if (x == p) return true;
            for (uint64_t x : cfg.Q0) if (x == p) return true;
            return false;
        };
        for (size_t i = static_cast<size_t>(cfg.pool_start_idx);
             i < tbl.all_primes.size() && static_cast<int>(pool.size()) < cfg.L_size + cfg.R_size; ++i) {
            if (!is_used(tbl.all_primes[i])) pool.push_back(tbl.all_primes[i]);
        }
        std::vector<uint64_t> L_p(pool.begin(), pool.begin() + cfg.L_size);
        std::vector<uint64_t> R_p(pool.begin() + cfg.L_size, pool.end());

        uint64_t base_sum_mod = 0;
        double base_S = 0.0;
        for (uint64_t p : cfg.P_base) {
            base_sum_mod = (base_sum_mod + mod_inv_u64(p, M2)) % M2;
            base_S += 1.0 / static_cast<double>(p);
        }
        std::vector<uint64_t> L_inv(cfg.L_size), R_inv(cfg.R_size);
        std::vector<double> L_f(cfg.L_size), R_f(cfg.R_size);
        for (int i = 0; i < cfg.L_size; ++i) {
            L_inv[i] = mod_inv_u64(L_p[i], M2);
            L_f[i] = 1.0 / static_cast<double>(L_p[i]);
        }
        for (int i = 0; i < cfg.R_size; ++i) {
            R_inv[i] = mod_inv_u64(R_p[i], M2);
            R_f[i] = 1.0 / static_cast<double>(R_p[i]);
        }

        double S_Q0 = 0.0;
        for (uint64_t q : cfg.Q0) S_Q0 += 1.0 / static_cast<double>(q);
        auto [BQ0, DQ0] = compute_A_D_u64(cfg.Q0);

        const uint32_t NL = 1u << cfg.L_size;
        const uint32_t NR = 1u << cfg.R_size;
        res.mitm_subsets_covered += static_cast<uint64_t>(NL) * static_cast<uint64_t>(NR);

        std::unordered_map<uint64_t, std::vector<uint32_t>> table;
        table.reserve(NL * 2);
        std::vector<uint64_t> L_mod(NL, 0);
        std::vector<double> L_S(NL, 0.0);
        L_mod[0] = base_sum_mod;
        L_S[0] = base_S;
        table[base_sum_mod].push_back(0);
        for (uint32_t m = 1; m < NL; ++m) {
            int b = __builtin_ctz(m);
            uint32_t prev = m & (m - 1);
            uint64_t sm = L_mod[prev] + L_inv[b];
            if (sm >= M2) sm -= M2;
            L_mod[m] = sm;
            L_S[m] = L_S[prev] + L_f[b];
            table[sm].push_back(m);
        }

        std::vector<uint64_t> R_mod(NR, 0);
        std::vector<double> R_S(NR, 0.0);
        for (uint32_t m = 0; m < NR; ++m) {
            if (m > 0) {
                int b = __builtin_ctz(m);
                uint32_t prev = m & (m - 1);
                uint64_t sm = R_mod[prev] + R_inv[b];
                if (sm >= M2) sm -= M2;
                R_mod[m] = sm;
                R_S[m] = R_S[prev] + R_f[b];
            }
            uint64_t need = (target_mod >= R_mod[m]) ? (target_mod - R_mod[m])
                                                     : (target_mod + M2 - R_mod[m]);
            auto it = table.find(need);
            if (it == table.end()) continue;

            for (uint32_t lm : it->second) {
                ++res.mitm_q2_congruence_hits;
                double SP = L_S[lm] + R_S[m];
                if (SP <= 1.0 - 1e-12) continue;
                if (SP * S_Q0 >= 1.0 + 1e-12) continue;

                std::vector<uint64_t> P_set = cfg.P_base;
                for (int i = 0; i < cfg.L_size; ++i) if (lm & (1u << i)) P_set.push_back(L_p[i]);
                for (int i = 0; i < cfg.R_size; ++i) if (m & (1u << i)) P_set.push_back(R_p[i]);
                std::sort(P_set.begin(), P_set.end());

                // Check bit-length fits u256 (< 250 bits)
                double bits_P = 0.0;
                for (uint64_t p : P_set) bits_P += std::log2(static_cast<double>(p));
                if (bits_P > 248.0) continue;

                auto [AP, DP] = compute_A_D_u64(P_set);
                if (AP <= DP) continue;
                auto [C, rem_c] = u256::divmod(AP, DQ0);
                assert(rem_c.is_zero());
                u256 CBQ0 = C * BQ0;
                if (CBQ0 >= DP) continue;
                u256 num = DP - CBQ0;
                u256 g = u256::gcd(num, AP);
                u256 u = num / g;
                u256 v = AP / g;

                u256 q_out, q1_out, q2_out, p_out;
                if (check_1prime_completion(u, v, q_out)) {
                    ++res.one_prime_completions_found;
                    std::vector<u256> P_u, Q_u;
                    for (uint64_t p : P_set) P_u.push_back(u256(p));
                    for (uint64_t q : cfg.Q0) Q_u.push_back(u256(q));
                    Q_u.push_back(q_out);
                    std::sort(Q_u.begin(), Q_u.end());
                    if (check_exact_solution_u256(P_u, Q_u)) {
                        ++res.full_solutions_found;
                        res.exact_solutions.push_back(make_near_miss(P_u, Q_u, "regime_C_mitm_1p"));
                    }
                }
                if (check_2prime_completion(u, v, q1_out, q2_out)) {
                    ++res.two_prime_completions_found;
                    std::vector<u256> P_u, Q_u;
                    for (uint64_t p : P_set) P_u.push_back(u256(p));
                    for (uint64_t q : cfg.Q0) Q_u.push_back(u256(q));
                    Q_u.push_back(q1_out);
                    Q_u.push_back(q2_out);
                    std::sort(Q_u.begin(), Q_u.end());
                    if (check_exact_solution_u256(P_u, Q_u)) {
                        ++res.full_solutions_found;
                        res.exact_solutions.push_back(make_near_miss(P_u, Q_u, "regime_C_mitm_2p"));
                    }
                }
                if (check_1plus1_split_completion(AP, DP, BQ0, DQ0, p_out, q_out)) {
                    ++res.one_plus_one_completions_found;
                    std::vector<u256> P_u, Q_u;
                    for (uint64_t p : P_set) P_u.push_back(u256(p));
                    for (uint64_t q : cfg.Q0) Q_u.push_back(u256(q));
                    P_u.push_back(p_out);
                    Q_u.push_back(q_out);
                    std::sort(P_u.begin(), P_u.end());
                    std::sort(Q_u.begin(), Q_u.end());
                    if (check_exact_solution_u256(P_u, Q_u)) {
                        ++res.full_solutions_found;
                        res.exact_solutions.push_back(make_near_miss(P_u, Q_u, "regime_C_mitm_1p1"));
                    }
                }

                // Full cofactor verification via Stage 1/2/3
                uint64_t a1 = AP.mod_u64(M1_MOD);
                uint64_t d1 = DP.mod_u64(M1_MOD);
                double log2A_hi = std::log2(static_cast<double>(AP.to_long_double())) + 1e-4;
                uint32_t dmask = 0;
                if (stage1_filter(a1, d1, SP, log2A_hi, tbl.U_after_23, dmask)) {
                    std::vector<u256> Y_found;
                    uint64_t s3_hits = 0;
                    auto st = verify_exact_dual_pair(AP, DP, dmask, tbl, Y_found, s3_hits);
                    if (st == VerifyStatus::EXACT_SOLUTION) {
                        ++res.full_solutions_found;
                        std::vector<u256> P_u;
                        for (uint64_t p : P_set) P_u.push_back(u256(p));
                        res.exact_solutions.push_back(make_near_miss(P_u, Y_found, "regime_C_mitm_full"));
                    }
                }
            }
        }
    }

    // ------------------------------------------------------------------
    // C2: Saddle-Point Balanced 58-64 Prime Core 1+1 Split & 1p/2p Completion Sweep
    //     Targets @nt-theorist's peak-density regime (|P| ~ |Q| ~ 30, D_P, D_Q ~ 10^58..10^65,
    //     exact u256/u512 arithmetic!) and records ultra-close exact disjoint prime-set near-misses!
    // ------------------------------------------------------------------
    {
        // Base balanced splits of {2..29} extended cleanly with alternating primes up to p_64 = 311
        const std::vector<std::pair<std::vector<uint64_t>, std::vector<uint64_t>>> base_splits = {
            {{2, 7, 13, 19},      {3, 5, 11, 17, 23, 29}},
            {{2, 11, 13, 17, 23}, {3, 5, 7, 19, 29}},
            {{2, 7, 19, 23, 29},  {3, 5, 11, 13, 17}},
            {{2, 5, 13, 17, 29},  {3, 7, 11, 19, 23}},
            {{2, 11, 17, 19, 29}, {3, 5, 7, 13, 23}}
        };

        std::mt19937_64 rng(30720261201ULL);
        for (size_t sidx = 0; sidx < base_splits.size(); ++sidx) {
            // Build balanced 58-64 prime partitions of primes[0..65] around each base split
            for (int trial = 0; trial < 10000; ++trial) {
                std::vector<uint64_t> P0 = base_splits[sidx].first;
                std::vector<uint64_t> Q0 = base_splits[sidx].second;
                double SP = 0.0, SQ = 0.0;
                double bP = 0.0, bQ = 0.0;
                for (uint64_t p : P0) { SP += 1.0 / p; bP += std::log2(static_cast<double>(p)); }
                for (uint64_t q : Q0) { SQ += 1.0 / q; bQ += std::log2(static_cast<double>(q)); }

                // Distribute primes from index 10 (31) up to index 63 (311) to keep S(P0)*S(Q0) just < 1
                // and both bitlengths <= 240 bits (guaranteed zero overflow in u256/u512!)
                int top_idx = 58 + static_cast<int>(rng() % 8); // 58..65
                for (int idx = 10; idx < top_idx; ++idx) {
                    uint64_t pr = tbl.all_primes[idx];
                    double ip = 1.0 / static_cast<double>(pr);
                    double lp = std::log2(static_cast<double>(pr));
                    bool canP = (bP + lp <= 238.0) && ((SP + ip) * SQ < 1.0);
                    bool canQ = (bQ + lp <= 238.0) && (SP * (SQ + ip) < 1.0);
                    if (!canP && !canQ) continue;
                    bool pickP = false;
                    if (canP && canQ) {
                        // Prefer keeping S(P) slightly > S(Q) or randomized balanced
                        if (SP < SQ) pickP = (rng() % 4 != 0);
                        else pickP = (rng() % 4 == 0);
                    } else {
                        pickP = canP;
                    }
                    if (pickP) { P0.push_back(pr); SP += ip; bP += lp; }
                    else       { Q0.push_back(pr); SQ += ip; bQ += lp; }
                }
                if (SP * SQ >= 1.0 - 1e-12 || SP * SQ < 0.96) continue;
                std::sort(P0.begin(), P0.end());
                std::sort(Q0.begin(), Q0.end());

                ++res.saddle_balanced_pairs_tested;
                auto [AP0, DP0] = compute_A_D_u64(P0);
                auto [BQ0, DQ0] = compute_A_D_u64(Q0);

                // 1. Exact O(1) 1+1 split completion (u512 exact!)
                u256 p_out, q_out;
                if (check_1plus1_split_completion(AP0, DP0, BQ0, DQ0, p_out, q_out)) {
                    ++res.one_plus_one_completions_found;
                    std::vector<u256> Pu, Qu;
                    for (uint64_t p : P0) Pu.push_back(u256(p));
                    for (uint64_t q : Q0) Qu.push_back(u256(q));
                    Pu.push_back(p_out);
                    Qu.push_back(q_out);
                    std::sort(Pu.begin(), Pu.end());
                    std::sort(Qu.begin(), Qu.end());
                    if (check_exact_solution_u256(Pu, Qu)) {
                        ++res.full_solutions_found;
                        res.exact_solutions.push_back(make_near_miss(Pu, Qu, "regime_C_saddle_1p1"));
                    }
                }

                // 2. Find closest exact disjoint prime completion q_near to close 1/S(P0) - S(Q0)
                //    (also checks exact 1-prime completion!)
                double rem = (1.0 / SP) - SQ;
                if (rem > 1e-7 && rem < 0.01) {
                    uint64_t q_est = static_cast<uint64_t>(std::llround(1.0 / rem));
                    if (q_est >= 313 && q_est <= 100000) {
                        auto it = std::lower_bound(tbl.all_primes.begin(), tbl.all_primes.end(), q_est);
                        for (int delta = -1; delta <= 0; ++delta) {
                            if (delta == -1 && it == tbl.all_primes.begin()) continue;
                            if (delta == 0 && it == tbl.all_primes.end()) continue;
                            uint64_t qc = *(it + delta);
                            if (bQ + std::log2(static_cast<double>(qc)) > 248.0) continue;
                            if (std::binary_search(P0.begin(), P0.end(), qc) ||
                                std::binary_search(Q0.begin(), Q0.end(), qc)) continue;
                            double err = std::abs(SP * (SQ + 1.0 / static_cast<double>(qc)) - 1.0);
                            if (err < 1e-8) {
                                std::vector<u256> Pu, Qu;
                                for (uint64_t p : P0) Pu.push_back(u256(p));
                                for (uint64_t q : Q0) Qu.push_back(u256(q));
                                Qu.push_back(u256(qc));
                                std::sort(Qu.begin(), Qu.end());
                                if (check_exact_solution_u256(Pu, Qu)) {
                                    ++res.one_prime_completions_found;
                                    ++res.full_solutions_found;
                                    res.exact_solutions.push_back(make_near_miss(Pu, Qu, "regime_C_saddle_1p"));
                                } else if (res.closest_completions.size() < 20 ||
                                           err < res.closest_completions.back().abs_error) {
                                    res.closest_completions.push_back(
                                        make_near_miss(Pu, Qu, "regime_C_saddle_balanced_1p_nearmiss"));
                                    std::sort(res.closest_completions.begin(), res.closest_completions.end(),
                                              [](const NearMiss& a, const NearMiss& b) {
                                                  return a.abs_error < b.abs_error;
                                              });
                                    if (res.closest_completions.size() > 20) res.closest_completions.resize(20);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // ------------------------------------------------------------------
    // C3: Direct exhaustive (P, Q0) 1-prime, 2-prime & 1+1 split remainder sweep
    // ------------------------------------------------------------------
    {
        const int NP = 14, NQ = 12;
        std::vector<uint64_t> P_pool(tbl.all_primes.begin(), tbl.all_primes.begin() + NP);
        struct SetInfo {
            uint32_t mask;
            double S;
            u256 A, D;
            std::vector<u256> elems;
        };
        std::vector<SetInfo> Ps, Q0s;
        for (uint32_t m = 1; m < (1u << NP); ++m) {
            if (__builtin_popcount(m) < 3) continue;
            double S = 0.0;
            for (int i = 0; i < NP; ++i) if (m & (1u << i)) S += 1.0 / static_cast<double>(P_pool[i]);
            if (S <= 1.0) continue;
            SetInfo si;
            si.mask = m; si.S = S; si.A = u256(0); si.D = u256(1);
            for (int i = 0; i < NP; ++i) {
                if (m & (1u << i)) {
                    si.A = si.A.mul_u64(P_pool[i]) + si.D;
                    si.D = si.D.mul_u64(P_pool[i]);
                    si.elems.push_back(u256(P_pool[i]));
                }
            }
            if (si.A > si.D) Ps.push_back(std::move(si));
        }
        for (uint32_t m = 1; m < (1u << NQ); ++m) {
            double S = 0.0;
            for (int i = 0; i < NQ; ++i) if (m & (1u << i)) S += 1.0 / static_cast<double>(P_pool[i]);
            if (S >= 1.0) continue;
            SetInfo si;
            si.mask = m; si.S = S; si.A = u256(0); si.D = u256(1);
            for (int i = 0; i < NQ; ++i) {
                if (m & (1u << i)) {
                    si.A = si.A.mul_u64(P_pool[i]) + si.D;
                    si.D = si.D.mul_u64(P_pool[i]);
                    si.elems.push_back(u256(P_pool[i]));
                }
            }
            if (si.A < si.D) Q0s.push_back(std::move(si));
        }
        for (const auto& ps : Ps) {
            for (const auto& qs : Q0s) {
                if (ps.mask & qs.mask) continue;
                if (ps.S * qs.S >= 1.0 - 1e-12) continue;
                ++res.direct_pairs_tested;
                auto [C, rem_c] = u256::divmod(ps.A, qs.D);
                if (!rem_c.is_zero()) continue;
                u256 CB = C * qs.A;
                if (CB >= ps.D) continue;
                u256 num = ps.D - CB;
                u256 g = u256::gcd(num, ps.A);
                u256 u = num / g;
                u256 v = ps.A / g;
                u256 q_out, q1_out, q2_out;
                if (check_1prime_completion(u, v, q_out)) {
                    ++res.one_prime_completions_found;
                    std::vector<u256> Q_u = qs.elems;
                    Q_u.push_back(q_out);
                    std::sort(Q_u.begin(), Q_u.end());
                    if (check_exact_solution_u256(ps.elems, Q_u)) {
                        ++res.full_solutions_found;
                        res.exact_solutions.push_back(make_near_miss(ps.elems, Q_u, "regime_C_direct_1p"));
                    }
                }
                if (check_2prime_completion(u, v, q1_out, q2_out)) {
                    ++res.two_prime_completions_found;
                    std::vector<u256> Q_u = qs.elems;
                    Q_u.push_back(q1_out);
                    Q_u.push_back(q2_out);
                    std::sort(Q_u.begin(), Q_u.end());
                    if (check_exact_solution_u256(ps.elems, Q_u)) {
                        ++res.full_solutions_found;
                        res.exact_solutions.push_back(make_near_miss(ps.elems, Q_u, "regime_C_direct_2p"));
                    }
                }
            }
        }
    }

    std::sort(res.closest_completions.begin(), res.closest_completions.end(),
              [](const NearMiss& a, const NearMiss& b) { return a.abs_error < b.abs_error; });
    if (res.closest_completions.size() > 15) res.closest_completions.resize(15);

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_seconds = std::chrono::duration<double>(t1 - t0).count();
    return res;
}

// ============================================================================
// 12. Strict JSON Output Helper
// ============================================================================
static std::string json_escape(const std::string& s) {
    std::string o;
    for (char c : s) {
        if (c == '"') o += "\\\"";
        else if (c == '\\') o += "\\\\";
        else o += c;
    }
    return o;
}

static void write_near_miss_json(std::ostream& os, const NearMiss& nm, const std::string& indent) {
    os << indent << "{\n";
    os << indent << "  \"P\": [";
    for (size_t i = 0; i < nm.P.size(); ++i) {
        if (i) os << ", ";
        os << nm.P[i];
    }
    os << "],\n";
    os << indent << "  \"Q\": [";
    for (size_t i = 0; i < nm.Q.size(); ++i) {
        if (i) os << ", ";
        os << nm.Q[i];
    }
    os << "],\n";
    os << indent << "  \"A_P\": \"" << nm.A_P << "\",\n";
    os << indent << "  \"D_P\": \"" << nm.D_P << "\",\n";
    os << indent << "  \"B_Q\": \"" << nm.B_Q << "\",\n";
    os << indent << "  \"D_Q\": \"" << nm.D_Q << "\",\n";
    os << indent << "  \"A_P_equals_D_Q\": " << (nm.A_P_equals_D_Q ? "true" : "false") << ",\n";
    double err = std::isfinite(nm.abs_error) ? nm.abs_error : 1.0;
    os << indent << "  \"abs_error\": " << std::scientific << std::setprecision(15) << err << ",\n";
    os << indent << "  \"error_num\": \"" << nm.error_num << "\",\n";
    os << indent << "  \"error_den\": \"" << nm.error_den << "\",\n";
    os << indent << "  \"regime\": \"" << json_escape(nm.regime) << "\"\n";
    os << indent << "}";
}

// ============================================================================
// 13. Main Entry Point
// ============================================================================
int main(int argc, char** argv) {
    bool self_test_only = false;
    int N_exact = 43;   // Exhausts all 2^43 = 8.796 trillion subsets (p_43 = 191, fits u256!)
    int N_direct = 26;  // Independent direct DFS cross-check without AM-GM pruning
    int N_tel = 17;     // Complete exact factorization telemetry for all 2^17 subsets
    int num_threads = static_cast<int>(std::thread::hardware_concurrency());
    if (num_threads <= 0) num_threads = 4;
    std::string output_path = "research/exact_search_results.json";

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--self-test") {
            self_test_only = true;
        } else if (arg == "--n-exact" && i + 1 < argc) {
            N_exact = std::stoi(argv[++i]);
        } else if (arg == "--n-direct" && i + 1 < argc) {
            N_direct = std::stoi(argv[++i]);
        } else if (arg == "--n-tel" && i + 1 < argc) {
            N_tel = std::stoi(argv[++i]);
        } else if (arg == "--threads" && i + 1 < argc) {
            num_threads = std::stoi(argv[++i]);
        } else if (arg == "--output" && i + 1 < argc) {
            output_path = argv[++i];
        }
    }

    PipelineTables tbl;

    // Mandatory positive controls ALWAYS run first
    auto st = run_self_test(tbl);
    std::cout << "[SELF-TEST] " << st.summary << " => "
              << (st.all_passed ? "ALL PASSED" : "FAILED") << "\n";
    if (!st.all_passed) {
        std::cerr << "ERROR: Self-test failed! Aborting.\n";
        return 1;
    }
    if (self_test_only) {
        return 0;
    }

    std::cout << "Running Erdos #307 Exact Search Engine with " << num_threads << " threads...\n";

    // Regime A0: Direct DFS cross-check (without AM-GM pruning) on first N_direct primes
    std::cout << "[Regime A0] Direct DFS cross-check (no AM-GM) on 2^" << N_direct
              << " subsets (p_" << N_direct << " = " << tbl.all_primes[N_direct - 1] << ")...\n" << std::flush;
    auto regA0 = run_regime_A1(N_direct, num_threads, tbl, false);
    std::cout << "  Done in " << std::fixed << std::setprecision(3) << regA0.elapsed_seconds
              << "s | covered=" << regA0.total_subsets_covered
              << " | passed_s1=" << regA0.passed_stage1_q2_and_U23
              << " | passed_s2=" << regA0.passed_stage2_q2_and_U1009
              << " | solutions=" << regA0.solutions_found << "\n" << std::flush;

    // Regime A1: Exact Exhaustive Small Prime Sets up to N_exact (AM-GM + q^2-duality + U(B, R))
    std::cout << "[Regime A1] Exhausting all 2^" << N_exact
              << " subsets of first " << N_exact << " primes (p_" << N_exact
              << " = " << tbl.all_primes[N_exact - 1] << ")...\n" << std::flush;
    auto regA1 = run_regime_A1(N_exact, num_threads, tbl, true);
    std::cout << "  Done in " << std::fixed << std::setprecision(3) << regA1.elapsed_seconds
              << "s | covered=" << regA1.total_subsets_covered
              << " | pruned_amgm=" << regA1.pruned_by_am_gm
              << " | amgm_leaves=" << regA1.leaves_surviving_am_gm
              << " | passed_s1=" << regA1.passed_stage1_q2_and_U23
              << " | passed_s2=" << regA1.passed_stage2_q2_and_U1009
              << " | solutions=" << regA1.solutions_found << "\n" << std::flush;

    // Regime A2: Complete Exact Squarefree & 2-Cycle Telemetry
    std::cout << "[Regime A2] Complete squarefree & 2-cycle telemetry for all 2^" << N_tel
              << " subsets (p_" << N_tel << " = " << tbl.all_primes[N_tel - 1] << ")...\n" << std::flush;
    auto regA2 = run_regime_A2(N_tel, num_threads, tbl);
    std::cout << "  Done in " << std::fixed << std::setprecision(3) << regA2.elapsed_seconds
              << "s | sf=" << regA2.squarefree_A_count << "/" << regA2.total_subsets_telemetry
              << " (" << std::fixed << std::setprecision(2)
              << (100.0 * static_cast<double>(regA2.squarefree_A_count) /
                  static_cast<double>(regA2.total_subsets_telemetry))
              << "%) | max_prod=" << std::fixed << std::setprecision(6) << regA2.max_product_achieved
              << " | 2cycles=" << regA2.exact_2cycles_found << "\n" << std::flush;

    // Regime B: Exhaustive Small-|Q| Sweeps (|Q| = 2..8)
    std::cout << "[Regime B] Exhaustive small-|Q| sweeps (|Q| = 2..8)...\n" << std::flush;
    std::vector<SmallQSweepStat> regB;
    regB.push_back(run_regime_B_k(2, 100000, tbl, "Analytic bootstrap: |P| >= 1412, D_P > 10^5040.07"));
    regB.push_back(run_regime_B_k(3, 100000, tbl, "Analytic bootstrap: |P| >= 68, max(P) >= 349, D_P > 10^139.63"));
    regB.push_back(run_regime_B_k(4, 100000, tbl, "Exact U_excl(Q, B(Q)) pruning across all C(9592, 4) quadruples"));
    regB.push_back(run_regime_B_k(5,  10000, tbl, "Exact U_excl(Q, B(Q)) pruning across all C(1229, 5) 5-tuples"));
    regB.push_back(run_regime_B_k(6,   5000, tbl, "Exact U_excl(Q, B(Q)) pruning across all C(669, 6) 6-tuples"));
    regB.push_back(run_regime_B_k(7,   2000, tbl, "Exact U_excl(Q, B(Q)) pruning across all C(303, 7) 7-tuples"));
    regB.push_back(run_regime_B_k(8,   1000, tbl, "Exact U_excl(Q, B(Q)) pruning across all C(168, 8) 8-tuples"));
    for (const auto& b : regB) {
        std::cout << "  |Q|=" << b.k << " (max_q<=" << b.prime_bound
                  << ", box=" << std::scientific << std::setprecision(3) << b.total_tuples_in_box
                  << "): U_surv=" << b.candidates_surviving_U_bound
                  << ", q2_pass=" << b.passed_q2_duality
                  << ", sols=" << b.solutions_found
                  << " (" << std::fixed << std::setprecision(3) << b.elapsed_seconds << "s)\n"
                  << std::flush;
    }

    // Regime C: Meet-in-the-Middle mod M^2 + Saddle-Point 1+1 / 1p / 2p Completions
    std::cout << "[Regime C] Meet-in-the-Middle mod M^2 + saddle-point 1+1/1p/2p completions...\n"
              << std::flush;
    auto regC = run_regime_C(tbl);
    std::cout << "  Done in " << std::fixed << std::setprecision(3) << regC.elapsed_seconds
              << "s | cores=" << regC.mitm_cores_tested
              << " | mitm_subsets=" << regC.mitm_subsets_covered
              << " | q2_hits=" << regC.mitm_q2_congruence_hits
              << " | saddle_pairs=" << regC.saddle_balanced_pairs_tested
              << " | direct_pairs=" << regC.direct_pairs_tested
              << " | 1p=" << regC.one_prime_completions_found
              << " | 2p=" << regC.two_prime_completions_found
              << " | 1+1=" << regC.one_plus_one_completions_found
              << " | sols=" << regC.full_solutions_found;
    if (!regC.closest_completions.empty()) {
        std::cout << " | best_saddle_err=" << std::scientific << std::setprecision(4)
                  << regC.closest_completions[0].abs_error;
    }
    std::cout << "\n" << std::flush;

    // Collect any exact solutions across all regimes
    std::vector<NearMiss> all_solutions;
    for (const auto& s : regA0.exact_solutions) all_solutions.push_back(s);
    for (const auto& s : regA1.exact_solutions) all_solutions.push_back(s);
    for (const auto& b : regB) for (const auto& s : b.exact_solutions) all_solutions.push_back(s);
    for (const auto& s : regC.exact_solutions) all_solutions.push_back(s);

    if (!all_solutions.empty()) {
        std::cout << "\n!!! EXACT SOLUTION TO ERDOS #307 FOUND (" << all_solutions.size() << ") !!!\n";
    }

    // Write strict JSON output
    std::ofstream ofs(output_path);
    if (!ofs) {
        std::cerr << "ERROR: Could not open output file: " << output_path << "\n";
        return 1;
    }

    ofs << "{\n";
    ofs << "  \"engine\": \"exact_search_cpp20\",\n";
    ofs << "  \"problem\": \"Erdos Problem #307\",\n";
    ofs << "  \"threads\": " << num_threads << ",\n";
    ofs << "  \"exact_solution_found\": " << (all_solutions.empty() ? "false" : "true") << ",\n";
    ofs << "  \"exact_solutions\": [";
    if (!all_solutions.empty()) {
        ofs << "\n";
        for (size_t i = 0; i < all_solutions.size(); ++i) {
            if (i) ofs << ",\n";
            write_near_miss_json(ofs, all_solutions[i], "    ");
        }
        ofs << "\n  ";
    }
    ofs << "],\n";

    ofs << "  \"positive_controls\": {\n";
    ofs << "    \"all_passed\": " << (st.all_passed ? "true" : "false") << ",\n";
    ofs << "    \"arithmetic_and_factoring_ok\": " << (st.arithmetic_and_factoring_ok ? "true" : "false") << ",\n";
    ofs << "    \"am_gm_primorial_bound_ok\": " << (st.am_gm_primorial_bound_ok ? "true" : "false") << ",\n";
    ofs << "    \"relaxed_target_regimeA_ok\": " << (st.relaxed_target_regimeA_ok ? "true" : "false") << ",\n";
    ofs << "    \"relaxed_target_regimeB_ok\": " << (st.relaxed_target_regimeB_ok ? "true" : "false") << ",\n";
    ofs << "    \"relaxed_target_regimeC_ok\": " << (st.relaxed_target_regimeC_ok ? "true" : "false") << ",\n";
    ofs << "    \"barbeau_semiprime_identity_ok\": " << (st.barbeau_semiprime_identity_ok ? "true" : "false") << ",\n";
    ofs << "    \"q2_duality_pipeline_ok\": " << (st.q2_duality_pipeline_ok ? "true" : "false") << ",\n";
    ofs << "    \"summary\": \"" << json_escape(st.summary) << "\"\n";
    ofs << "  },\n";

    ofs << "  \"regime_A_direct_crosscheck\": {\n";
    ofs << "    \"N_primes\": " << regA0.N_primes << ",\n";
    ofs << "    \"max_prime\": " << regA0.max_prime << ",\n";
    ofs << "    \"uses_am_gm_pruning\": false,\n";
    ofs << "    \"total_subsets_covered\": " << regA0.total_subsets_covered << ",\n";
    ofs << "    \"passed_stage1_q2_and_U23\": " << regA0.passed_stage1_q2_and_U23 << ",\n";
    ofs << "    \"passed_stage2_q2_and_U1009\": " << regA0.passed_stage2_q2_and_U1009 << ",\n";
    ofs << "    \"solutions_found\": " << regA0.solutions_found << ",\n";
    ofs << "    \"elapsed_seconds\": " << std::fixed << std::setprecision(6) << regA0.elapsed_seconds << "\n";
    ofs << "  },\n";

    ofs << "  \"regime_A_exhaustive\": {\n";
    ofs << "    \"N_primes\": " << regA1.N_primes << ",\n";
    ofs << "    \"max_prime\": " << regA1.max_prime << ",\n";
    ofs << "    \"uses_am_gm_pruning\": true,\n";
    ofs << "    \"am_gm_threshold_log2\": " << std::fixed << std::setprecision(6) << tbl.log2_277_primorial << ",\n";
    ofs << "    \"statement\": \"No solution (P, Q) to Erdos #307 has P subset of first "
        << regA1.N_primes << " primes OR Q subset of first " << regA1.N_primes
        << " primes (with no upper bound on the dual set).\",\n";
    ofs << "    \"total_subsets_2_pow_N\": " << (1ULL << regA1.N_primes) << ",\n";
    ofs << "    \"total_subsets_covered\": " << regA1.total_subsets_covered << ",\n";
    ofs << "    \"pruned_by_am_gm\": " << regA1.pruned_by_am_gm << ",\n";
    ofs << "    \"leaves_surviving_am_gm\": " << regA1.leaves_surviving_am_gm << ",\n";
    ofs << "    \"passed_global_bound\": " << regA1.passed_global_bound << ",\n";
    ofs << "    \"passed_stage1_q2_and_U23\": " << regA1.passed_stage1_q2_and_U23 << ",\n";
    ofs << "    \"passed_stage2_q2_and_U1009\": " << regA1.passed_stage2_q2_and_U1009 << ",\n";
    ofs << "    \"solutions_found\": " << regA1.solutions_found << ",\n";
    ofs << "    \"elapsed_seconds\": " << std::fixed << std::setprecision(6) << regA1.elapsed_seconds << "\n";
    ofs << "  },\n";

    ofs << "  \"regime_A_squarefree_telemetry\": {\n";
    ofs << "    \"N_telemetry\": " << regA2.N_telemetry << ",\n";
    ofs << "    \"max_prime_telemetry\": " << regA2.max_prime_telemetry << ",\n";
    ofs << "    \"total_subsets_telemetry\": " << regA2.total_subsets_telemetry << ",\n";
    ofs << "    \"squarefree_A_count\": " << regA2.squarefree_A_count << ",\n";
    ofs << "    \"squarefree_fraction\": " << std::fixed << std::setprecision(6)
        << (static_cast<double>(regA2.squarefree_A_count) / static_cast<double>(regA2.total_subsets_telemetry)) << ",\n";
    ofs << "    \"exact_2cycles_found\": " << regA2.exact_2cycles_found << ",\n";
    ofs << "    \"max_product_achieved\": " << std::fixed << std::setprecision(12) << regA2.max_product_achieved << ",\n";
    ofs << "    \"elapsed_seconds\": " << std::fixed << std::setprecision(6) << regA2.elapsed_seconds << ",\n";
    ofs << "    \"top_squarefree_dual_pairs\": [\n";
    for (size_t i = 0; i < regA2.top_squarefree_dual_pairs.size(); ++i) {
        if (i) ofs << ",\n";
        write_near_miss_json(ofs, regA2.top_squarefree_dual_pairs[i], "      ");
    }
    ofs << "\n    ]\n";
    ofs << "  },\n";

    ofs << "  \"regime_B_small_Q\": [\n";
    for (size_t idx = 0; idx < regB.size(); ++idx) {
        const auto& b = regB[idx];
        if (idx) ofs << ",\n";
        ofs << "    {\n";
        ofs << "      \"k\": " << b.k << ",\n";
        ofs << "      \"prime_bound\": " << b.prime_bound << ",\n";
        ofs << "      \"num_primes_up_to_bound\": " << b.num_primes << ",\n";
        ofs << "      \"total_tuples_in_box\": " << std::scientific << std::setprecision(10) << b.total_tuples_in_box << ",\n";
        ofs << "      \"candidates_surviving_U_bound\": " << b.candidates_surviving_U_bound << ",\n";
        ofs << "      \"passed_q2_duality\": " << b.passed_q2_duality << ",\n";
        ofs << "      \"solutions_found\": " << b.solutions_found << ",\n";
        ofs << "      \"elapsed_seconds\": " << std::fixed << std::setprecision(6) << b.elapsed_seconds << ",\n";
        ofs << "      \"analytic_note\": \"" << json_escape(b.analytic_note) << "\"\n";
        ofs << "    }";
    }
    ofs << "\n  ],\n";

    ofs << "  \"regime_C_mitm_completions\": {\n";
    ofs << "    \"mitm_cores_tested\": " << regC.mitm_cores_tested << ",\n";
    ofs << "    \"mitm_subsets_covered\": " << regC.mitm_subsets_covered << ",\n";
    ofs << "    \"mitm_q2_congruence_hits\": " << regC.mitm_q2_congruence_hits << ",\n";
    ofs << "    \"saddle_balanced_pairs_tested\": " << regC.saddle_balanced_pairs_tested << ",\n";
    ofs << "    \"direct_pairs_tested\": " << regC.direct_pairs_tested << ",\n";
    ofs << "    \"one_prime_completions_found\": " << regC.one_prime_completions_found << ",\n";
    ofs << "    \"two_prime_completions_found\": " << regC.two_prime_completions_found << ",\n";
    ofs << "    \"one_plus_one_completions_found\": " << regC.one_plus_one_completions_found << ",\n";
    ofs << "    \"full_solutions_found\": " << regC.full_solutions_found << ",\n";
    ofs << "    \"elapsed_seconds\": " << std::fixed << std::setprecision(6) << regC.elapsed_seconds << ",\n";
    ofs << "    \"closest_completions\": [";
    if (!regC.closest_completions.empty()) {
        ofs << "\n";
        for (size_t i = 0; i < regC.closest_completions.size(); ++i) {
            if (i) ofs << ",\n";
            write_near_miss_json(ofs, regC.closest_completions[i], "      ");
        }
        ofs << "\n    ";
    }
    ofs << "]\n";
    ofs << "  }\n";
    ofs << "}\n";
    ofs.close();

    std::cout << "Results written to " << output_path << "\n";
    return 0;
}
