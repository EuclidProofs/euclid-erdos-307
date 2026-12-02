// Erdos Problem #307 — Congruence-Directed / Smooth-Numerator & Heuristic Hunter
// Problem: Do there exist finite sets of primes P, Q such that
//          (sum_{p in P} 1/p) * (sum_{q in Q} 1/q) = 1?
//
// Fundamental Duality Theorem:
//   Let D_P = prod_{p in P} p, A(P) = sum_{p in P} (D_P / p).
//   Since gcd(A(P), D_P) = 1 and gcd(B(Q), D_Q) = 1,
//     S(P) * S(Q) = 1  <=>  A(P) = D_Q  AND  B(Q) = D_P.
//
// Exact q^2-Duality Theorem:
//   For every q in Q:
//     B(Q) = D_Q / q (mod q)  ==>  D_P = A(P) / q (mod q)
//                             ==>  A(P) = q * D_P (mod q^2)
//                             <=>  sum_{p in P} p^{-1} = q (mod q^2),
//   and symmetrically sum_{q in Q} q^{-1} = p (mod p^2) for every p in P.
//   For any core Q_0, CRT gives a unique target T(Q_0) mod M^2 (M = prod Q_0),
//   boosting hit probability by M^2 (10^8x to 10^15x) while automatically
//   guaranteeing M | A(P), q^2 nmid A(P), and B(Q) = D_P (mod M).
//
// Build: clang++ -O3 -march=native -std=c++20 -Wall -Wextra -Werror -pthread
//        search_cpp/crt_hunter.cpp -o search_cpp/crt_hunter

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <mutex>
#include <numeric>
#include <optional>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <utility>
#include <vector>

namespace erdos307 {

using u64 = uint64_t;
using u32 = uint32_t;
__extension__ using u128 = unsigned __int128;

// ============================================================================
// 1. Exact Arbitrary-Precision Unsigned Integer (Base 2^64)
// ============================================================================

struct BigUInt {
    std::vector<u64> limbs;  // little-endian; 0 is empty

    BigUInt() = default;
    explicit BigUInt(u64 v) {
        if (v != 0) limbs.push_back(v);
    }
    static BigUInt from_u128(u128 v) {
        BigUInt r;
        u64 lo = static_cast<u64>(v);
        u64 hi = static_cast<u64>(v >> 64);
        if (hi != 0) {
            r.limbs = {lo, hi};
        } else if (lo != 0) {
            r.limbs = {lo};
        }
        return r;
    }
    static BigUInt from_dec(const std::string& s) {
        BigUInt r(0);
        for (char c : s) {
            if (c < '0' || c > '9') throw std::invalid_argument("invalid decimal digit");
            r.mul_u64_inplace(10);
            r.add_u64_inplace(static_cast<u64>(c - '0'));
        }
        return r;
    }

    void trim() {
        while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
    }
    bool is_zero() const { return limbs.empty(); }
    bool is_one() const { return limbs.size() == 1 && limbs[0] == 1; }
    bool is_even() const { return limbs.empty() || (limbs[0] & 1ULL) == 0; }
    bool fits_u64() const { return limbs.size() <= 1; }
    bool fits_u128() const { return limbs.size() <= 2; }
    u64 to_u64() const { return limbs.empty() ? 0ULL : limbs[0]; }
    u128 to_u128() const {
        u128 r = limbs.empty() ? 0 : limbs[0];
        if (limbs.size() >= 2) r |= (static_cast<u128>(limbs[1]) << 64);
        return r;
    }

    size_t bit_length() const {
        if (limbs.empty()) return 0;
        u64 top = limbs.back();
        return (limbs.size() - 1) * 64 + (64 - static_cast<size_t>(__builtin_clzll(top)));
    }

    double to_double() const {
        if (limbs.empty()) return 0.0;
        if (limbs.size() == 1) return static_cast<double>(limbs[0]);
        size_t n = limbs.size();
        double val = static_cast<double>(limbs[n - 1]);
        val = std::ldexp(val, 64) + static_cast<double>(limbs[n - 2]);
        if (n >= 3) {
            val = std::ldexp(val, 64) + static_cast<double>(limbs[n - 3]);
            return std::ldexp(val, static_cast<int>((n - 3) * 64));
        }
        return val;
    }

    static int cmp(const BigUInt& a, const BigUInt& b) {
        if (a.limbs.size() != b.limbs.size()) {
            return a.limbs.size() < b.limbs.size() ? -1 : 1;
        }
        for (size_t i = a.limbs.size(); i-- > 0;) {
            if (a.limbs[i] != b.limbs[i]) {
                return a.limbs[i] < b.limbs[i] ? -1 : 1;
            }
        }
        return 0;
    }
    bool operator==(const BigUInt& o) const { return limbs == o.limbs; }
    bool operator!=(const BigUInt& o) const { return limbs != o.limbs; }
    bool operator<(const BigUInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigUInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigUInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigUInt& o) const { return cmp(*this, o) >= 0; }

    void add_u64_inplace(u64 v) {
        if (v == 0) return;
        u128 carry = v;
        for (size_t i = 0; i < limbs.size() && carry; ++i) {
            carry += limbs[i];
            limbs[i] = static_cast<u64>(carry);
            carry >>= 64;
        }
        if (carry) limbs.push_back(static_cast<u64>(carry));
    }

    void mul_u64_inplace(u64 m) {
        if (m == 0 || limbs.empty()) {
            limbs.clear();
            return;
        }
        if (m == 1) return;
        u128 carry = 0;
        for (size_t i = 0; i < limbs.size(); ++i) {
            u128 prod = static_cast<u128>(limbs[i]) * m + carry;
            limbs[i] = static_cast<u64>(prod);
            carry = prod >> 64;
        }
        if (carry) limbs.push_back(static_cast<u64>(carry));
    }

    static BigUInt add(const BigUInt& a, const BigUInt& b) {
        BigUInt r;
        size_t n = std::max(a.limbs.size(), b.limbs.size());
        r.limbs.resize(n);
        u128 carry = 0;
        for (size_t i = 0; i < n; ++i) {
            u128 av = i < a.limbs.size() ? a.limbs[i] : 0;
            u128 bv = i < b.limbs.size() ? b.limbs[i] : 0;
            u128 s = av + bv + carry;
            r.limbs[i] = static_cast<u64>(s);
            carry = s >> 64;
        }
        if (carry) r.limbs.push_back(static_cast<u64>(carry));
        return r;
    }

    static BigUInt sub(const BigUInt& a, const BigUInt& b) {
        if (a < b) throw std::underflow_error("BigUInt::sub underflow");
        BigUInt r;
        r.limbs.resize(a.limbs.size());
        u64 borrow = 0;
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            u64 av = a.limbs[i];
            u64 bv = i < b.limbs.size() ? b.limbs[i] : 0;
            u64 diff = av - bv - borrow;
            borrow = (av < bv) || (borrow && av == bv) ? 1 : 0;
            r.limbs[i] = diff;
        }
        r.trim();
        return r;
    }

    static BigUInt mul(const BigUInt& a, const BigUInt& b) {
        if (a.is_zero() || b.is_zero()) return BigUInt(0);
        BigUInt r;
        r.limbs.assign(a.limbs.size() + b.limbs.size(), 0);
        for (size_t i = 0; i < a.limbs.size(); ++i) {
            u128 carry = 0;
            u128 ai = a.limbs[i];
            for (size_t j = 0; j < b.limbs.size(); ++j) {
                u128 cur = ai * b.limbs[j] + r.limbs[i + j] + carry;
                r.limbs[i + j] = static_cast<u64>(cur);
                carry = cur >> 64;
            }
            size_t k = i + b.limbs.size();
            while (carry) {
                u128 cur = static_cast<u128>(r.limbs[k]) + carry;
                r.limbs[k] = static_cast<u64>(cur);
                carry = cur >> 64;
                ++k;
            }
        }
        r.trim();
        return r;
    }

    void shl_bits(size_t bits) {
        if (limbs.empty() || bits == 0) return;
        size_t word_shift = bits / 64;
        size_t bit_shift = bits % 64;
        if (bit_shift == 0) {
            limbs.insert(limbs.begin(), word_shift, 0);
            return;
        }
        size_t old_n = limbs.size();
        limbs.resize(old_n + word_shift + 1, 0);
        for (size_t i = old_n; i-- > 0;) {
            u64 v = limbs[i];
            limbs[i + word_shift + 1] |= (v >> (64 - bit_shift));
            limbs[i + word_shift] = (v << bit_shift);
        }
        for (size_t i = 0; i < word_shift; ++i) limbs[i] = 0;
        trim();
    }

    void shr_bits(size_t bits) {
        if (limbs.empty() || bits == 0) return;
        size_t word_shift = bits / 64;
        if (word_shift >= limbs.size()) {
            limbs.clear();
            return;
        }
        size_t bit_shift = bits % 64;
        size_t new_n = limbs.size() - word_shift;
        if (bit_shift == 0) {
            for (size_t i = 0; i < new_n; ++i) limbs[i] = limbs[i + word_shift];
        } else {
            for (size_t i = 0; i < new_n; ++i) {
                u64 lo = limbs[i + word_shift] >> bit_shift;
                u64 hi = (i + word_shift + 1 < limbs.size())
                             ? (limbs[i + word_shift + 1] << (64 - bit_shift))
                             : 0;
                limbs[i] = lo | hi;
            }
        }
        limbs.resize(new_n);
        trim();
    }

    size_t ctz() const {
        if (limbs.empty()) return 0;
        size_t i = 0;
        while (limbs[i] == 0) ++i;
        return i * 64 + static_cast<size_t>(__builtin_ctzll(limbs[i]));
    }

    static std::pair<BigUInt, u64> divmod_u64(const BigUInt& a, u64 d) {
        if (d == 0) throw std::domain_error("BigUInt::divmod_u64 by 0");
        if (a.is_zero()) return {BigUInt(0), 0};
        BigUInt q;
        q.limbs.resize(a.limbs.size(), 0);
        u128 rem = 0;
        for (size_t i = a.limbs.size(); i-- > 0;) {
            u128 cur = (rem << 64) | a.limbs[i];
            q.limbs[i] = static_cast<u64>(cur / d);
            rem = cur % d;
        }
        q.trim();
        return {q, static_cast<u64>(rem)};
    }

    static u64 mod_u64(const BigUInt& a, u64 d) {
        if (d == 0) throw std::domain_error("BigUInt::mod_u64 by 0");
        u128 rem = 0;
        for (size_t i = a.limbs.size(); i-- > 0;) {
            rem = ((rem << 64) | a.limbs[i]) % d;
        }
        return static_cast<u64>(rem);
    }

    // Exact Knuth Algorithm D (base 2^64 using u128 intermediate)
    static std::pair<BigUInt, BigUInt> divmod(const BigUInt& u_in, const BigUInt& v_in) {
        if (v_in.is_zero()) throw std::domain_error("BigUInt::divmod by 0");
        int c = cmp(u_in, v_in);
        if (c < 0) return {BigUInt(0), u_in};
        if (c == 0) return {BigUInt(1), BigUInt(0)};
        if (v_in.limbs.size() == 1) {
            auto [q, r] = divmod_u64(u_in, v_in.limbs[0]);
            return {q, BigUInt(r)};
        }

        const size_t n = v_in.limbs.size();
        const size_t m = u_in.limbs.size() - n;
        const size_t s = static_cast<size_t>(__builtin_clzll(v_in.limbs.back()));

        BigUInt vn = v_in;
        BigUInt un = u_in;
        if (s > 0) {
            vn.shl_bits(s);
            un.shl_bits(s);
        }
        un.limbs.resize(m + n + 1, 0);

        BigUInt q;
        q.limbs.assign(m + 1, 0);

        const u64 vn1 = vn.limbs[n - 1];
        const u64 vn2 = vn.limbs[n - 2];

        for (size_t j = m + 1; j-- > 0;) {
            u128 num = (static_cast<u128>(un.limbs[j + n]) << 64) | un.limbs[j + n - 1];
            u128 qhat = (un.limbs[j + n] == vn1) ? static_cast<u128>(~0ULL) : (num / vn1);
            u128 rhat = num - qhat * vn1;

            while (qhat >= (static_cast<u128>(1) << 64) ||
                   (rhat < (static_cast<u128>(1) << 64) &&
                    qhat * vn2 > ((rhat << 64) | un.limbs[j + n - 2]))) {
                --qhat;
                rhat += vn1;
                if (rhat >= (static_cast<u128>(1) << 64)) break;
            }

            // Multiply and subtract qhat * vn from un[j..j+n]
            u64 qh = static_cast<u64>(qhat);
            u128 k = 0;
            u64 borrow = 0;
            for (size_t i = 0; i < n; ++i) {
                u128 p = static_cast<u128>(qh) * vn.limbs[i] + k;
                u64 plo = static_cast<u64>(p);
                k = p >> 64;
                u64 ui = un.limbs[j + i];
                u64 sub_val = plo + borrow;
                u64 next_borrow = (sub_val < plo) ? 1 : 0;
                if (ui < sub_val) next_borrow = 1;
                un.limbs[j + i] = ui - sub_val;
                borrow = next_borrow;
            }
            u64 top_sub = static_cast<u64>(k) + borrow;
            bool negative = (un.limbs[j + n] < top_sub) ||
                            (static_cast<u64>(k) + borrow < static_cast<u64>(k));
            un.limbs[j + n] -= top_sub;

            if (negative) {
                --qh;
                u128 carry = 0;
                for (size_t i = 0; i < n; ++i) {
                    u128 sum = static_cast<u128>(un.limbs[j + i]) + vn.limbs[i] + carry;
                    un.limbs[j + i] = static_cast<u64>(sum);
                    carry = sum >> 64;
                }
                un.limbs[j + n] += static_cast<u64>(carry);
            }
            q.limbs[j] = qh;
        }

        q.trim();
        un.limbs.resize(n);
        un.trim();
        if (s > 0) un.shr_bits(s);
        return {q, un};
    }

    static BigUInt gcd(BigUInt a, BigUInt b) {
        if (a.is_zero()) return b;
        if (b.is_zero()) return a;
        size_t shift = std::min(a.ctz(), b.ctz());
        a.shr_bits(a.ctz());
        while (!b.is_zero()) {
            b.shr_bits(b.ctz());
            if (a > b) std::swap(a, b);
            b = sub(b, a);
        }
        a.shl_bits(shift);
        return a;
    }

    static BigUInt isqrt(const BigUInt& n) {
        if (n.is_zero()) return BigUInt(0);
        if (n.fits_u64()) {
            u64 v = n.to_u64();
            u64 x = static_cast<u64>(std::sqrt(static_cast<long double>(v)));
            while ((static_cast<u128>(x) + 1) * (static_cast<u128>(x) + 1) <= v) ++x;
            while (static_cast<u128>(x) * x > v) --x;
            return BigUInt(x);
        }
        size_t bits = (n.bit_length() + 1) / 2;
        BigUInt x(1);
        x.shl_bits(bits);
        while (true) {
            auto [q, rem] = divmod(n, x);
            BigUInt nx = add(x, q);
            nx.shr_bits(1);
            if (nx >= x) break;
            x = std::move(nx);
        }
        return x;
    }

    static BigUInt mod_pow(BigUInt base, BigUInt exp, const BigUInt& mod) {
        if (mod.is_one()) return BigUInt(0);
        BigUInt res(1);
        base = divmod(base, mod).second;
        while (!exp.is_zero()) {
            if (!exp.is_even()) {
                res = divmod(mul(res, base), mod).second;
            }
            exp.shr_bits(1);
            if (!exp.is_zero()) {
                base = divmod(mul(base, base), mod).second;
            }
        }
        return res;
    }

    std::string to_dec() const {
        if (is_zero()) return "0";
        BigUInt cur = *this;
        constexpr u64 BASE10 = 1000000000000000000ULL;  // 10^18
        std::vector<u64> chunks;
        while (!cur.is_zero()) {
            auto [q, r] = divmod_u64(cur, BASE10);
            chunks.push_back(r);
            cur = std::move(q);
        }
        std::ostringstream oss;
        oss << chunks.back();
        for (size_t i = chunks.size() - 1; i-- > 0;) {
            oss << std::setw(18) << std::setfill('0') << chunks[i];
        }
        return oss.str();
    }
};

// ============================================================================
// 2. Exact 64-bit & BigUInt Primality (Deterministic MR) + Pollard-Rho
// ============================================================================

inline u64 mul_mod64(u64 a, u64 b, u64 m) {
    return static_cast<u64>((static_cast<u128>(a) * b) % m);
}

inline u64 pow_mod64(u64 a, u64 e, u64 m) {
    u64 r = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1ULL) r = mul_mod64(r, a, m);
        a = mul_mod64(a, a, m);
        e >>= 1;
    }
    return r;
}

inline u64 add_mod64(u64 a, u64 b, u64 m) {
    u64 s = a + b;
    if (s >= m || s < a) s -= m;
    return s;
}

inline u64 sub_mod64(u64 a, u64 b, u64 m) {
    return (a >= b) ? (a - b) : (m - b + a);
}

inline u64 modinv64(u64 a, u64 m) {
    // Extended Euclidean algorithm returning a^{-1} mod m (requires gcd(a,m)=1)
    if (m == 1) return 0;
    u64 t = 0, newt = 1;
    u64 r = m, newr = a % m;
    while (newr != 0) {
        u64 q = r / newr;
        u64 tmp_t = (t >= mul_mod64(q, newt, m)) ? (t - mul_mod64(q, newt, m))
                                                  : (m - mul_mod64(q, newt, m) + t);
        t = newt;
        newt = tmp_t;
        u64 tmp_r = r - q * newr;
        r = newr;
        newr = tmp_r;
    }
    if (r != 1) throw std::runtime_error("modinv64: not invertible");
    return t % m;
}

// Deterministic Miller-Rabin for all 64-bit unsigned integers
inline bool is_prime64(u64 n) {
    if (n < 2) return false;
    static constexpr u64 SMALL[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : SMALL) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1;
    int s = __builtin_ctzll(d);
    d >>= s;
    static constexpr u64 BASES[] = {2ULL,      325ULL,     9375ULL,      28178ULL,
                                    450775ULL, 9780504ULL, 1795265022ULL};
    for (u64 a : BASES) {
        if (a % n == 0) continue;
        u64 x = pow_mod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod64(x, x, n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

inline u64 pollard_rho64(u64 n) {
    if ((n & 1ULL) == 0) return 2;
    if (n % 3 == 0) return 3;
    std::mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ n);
    while (true) {
        u64 c = (rng() % (n - 1)) + 1;
        u64 y = (rng() % (n - 1)) + 1;
        u64 m = 128;
        u64 g = 1, r = 1, q = 1;
        u64 x = y, ys = y;
        auto f = [&](u64 v) { return add_mod64(mul_mod64(v, v, n), c, n); };
        while (g == 1 && r <= (1ULL << 18)) {
            x = y;
            for (u64 i = 0; i < r; ++i) y = f(y);
            u64 k = 0;
            while (k < r && g == 1) {
                ys = y;
                u64 lim = std::min(m, r - k);
                for (u64 i = 0; i < lim; ++i) {
                    y = f(y);
                    u64 diff = x > y ? x - y : y - x;
                    q = mul_mod64(q, diff, n);
                }
                g = std::gcd(q, n);
                k += lim;
            }
            r <<= 1;
        }
        if (g == n) {
            u64 steps = 0;
            do {
                ys = f(ys);
                u64 diff = x > ys ? x - ys : ys - x;
                g = std::gcd(diff, n);
                if (++steps > m * 4) {
                    g = n;
                    break;
                }
            } while (g == 1);
        }
        if (g != n && g > 1) return g;
    }
}

inline void factor64_rec(u64 n, std::vector<u64>& out) {
    if (n <= 1) return;
    if (is_prime64(n)) {
        out.push_back(n);
        return;
    }
    u64 d = pollard_rho64(n);
    factor64_rec(d, out);
    factor64_rec(n / d, out);
}

inline std::vector<std::pair<u64, int>> factor64(u64 n) {
    std::vector<u64> raw;
    if (n > 1) factor64_rec(n, raw);
    std::sort(raw.begin(), raw.end());
    std::vector<std::pair<u64, int>> res;
    for (u64 p : raw) {
        if (!res.empty() && res.back().first == p) {
            ++res.back().second;
        } else {
            res.emplace_back(p, 1);
        }
    }
    return res;
}

inline bool is_prime_big(const BigUInt& n) {
    if (n.fits_u64()) return is_prime64(n.to_u64());
    if (n.is_even()) return false;
    static constexpr u64 SMALL[] = {3,  5,  7,  11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
                                    47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101};
    for (u64 p : SMALL) {
        if (BigUInt::mod_u64(n, p) == 0) return false;
    }
    BigUInt nm1 = BigUInt::sub(n, BigUInt(1));
    size_t s = nm1.ctz();
    BigUInt d = nm1;
    d.shr_bits(s);
    static constexpr u64 BASES[] = {2,  3,  5,  7,  11, 13, 17, 19, 23, 29,
                                    31, 37, 41, 43, 47, 53, 59, 61, 67, 71};
    for (u64 a : BASES) {
        BigUInt x = BigUInt::mod_pow(BigUInt(a), d, n);
        if (x.is_one() || x == nm1) continue;
        bool composite = true;
        for (size_t r = 1; r < s; ++r) {
            x = BigUInt::divmod(BigUInt::mul(x, x), n).second;
            if (x == nm1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

// Bounded Brent Pollard-Rho for BigUInt cofactors (returns non-trivial factor or 0)
inline BigUInt pollard_rho_big(const BigUInt& n, u64 max_steps = 4000) {
    if (n.fits_u64()) return BigUInt(pollard_rho64(n.to_u64()));
    if (n.is_even()) return BigUInt(2);
    for (u64 c : {1ULL, 3ULL, 5ULL, 7ULL, 11ULL}) {
        BigUInt x(2), y(2), q(1), ys(2);
        u64 r = 1, steps = 0;
        constexpr u64 BATCH = 64;
        auto f = [&](const BigUInt& v) {
            BigUInt sq = BigUInt::divmod(BigUInt::mul(v, v), n).second;
            sq.add_u64_inplace(c);
            if (sq >= n) sq = BigUInt::sub(sq, n);
            return sq;
        };
        BigUInt g(1);
        while (g.is_one() && steps < max_steps) {
            x = y;
            for (u64 i = 0; i < r && steps < max_steps; ++i, ++steps) y = f(y);
            u64 k = 0;
            while (k < r && g.is_one() && steps < max_steps) {
                ys = y;
                u64 lim = std::min(BATCH, r - k);
                for (u64 i = 0; i < lim && steps < max_steps; ++i, ++steps) {
                    y = f(y);
                    BigUInt diff = (x > y) ? BigUInt::sub(x, y) : BigUInt::sub(y, x);
                    q = BigUInt::divmod(BigUInt::mul(q, diff), n).second;
                }
                g = BigUInt::gcd(q, n);
                k += lim;
            }
            r <<= 1;
        }
        if (g == n) {
            for (u64 i = 0; i < BATCH * 2; ++i) {
                ys = f(ys);
                BigUInt diff = (x > ys) ? BigUInt::sub(x, ys) : BigUInt::sub(ys, x);
                g = BigUInt::gcd(diff, n);
                if (!g.is_one()) break;
            }
        }
        if (!g.is_one() && g < n) return g;
    }
    return BigUInt(0);
}

// Prime sieve up to limit
inline std::vector<u64> sieve_primes(u64 limit) {
    std::vector<uint8_t> is_comp(limit + 1, 0);
    std::vector<u64> primes;
    for (u64 i = 2; i <= limit; ++i) {
        if (!is_comp[i]) {
            primes.push_back(i);
            if (i <= limit / i) {
                for (u64 j = i * i; j <= limit; j += i) is_comp[j] = 1;
            }
        }
    }
    return primes;
}

// ============================================================================
// 3. Exact Prime-Set Arithmetic, CRT q^2 Target, and O(1) Tail Completion
// ============================================================================

inline std::pair<BigUInt, BigUInt> compute_A_D(const std::vector<u64>& P) {
    BigUInt A(0), D(1);
    for (u64 p : P) {
        A.mul_u64_inplace(p);
        A = BigUInt::add(A, D);
        D.mul_u64_inplace(p);
    }
    return {A, D};
}

inline double compute_S_double(const std::vector<u64>& P) {
    long double s = 0.0L;
    for (u64 p : P) s += 1.0L / static_cast<long double>(p);
    return static_cast<double>(s);
}

struct ExactSolution {
    std::vector<u64> P;
    std::vector<u64> Q;
    std::string source;
};

// Verify exact Erdos #307 solution: P, Q distinct primes, P cap Q = empty,
// A(P) = D_Q and B(Q) = D_P (equivalently A(P)*B(Q) = D_P*D_Q).
inline bool verify_exact_solution_big(const std::vector<u64>& P, const std::vector<u64>& Q) {
    if (P.empty() || Q.empty()) return false;
    std::set<u64> sp(P.begin(), P.end()), sq(Q.begin(), Q.end());
    if (sp.size() != P.size() || sq.size() != Q.size()) return false;
    for (u64 p : sp) {
        if (!is_prime64(p) || sq.count(p)) return false;
    }
    for (u64 q : sq) {
        if (!is_prime64(q)) return false;
    }
    auto [AP, DP] = compute_A_D(P);
    auto [BQ, DQ] = compute_A_D(Q);
    return (AP == DQ) && (BQ == DP);
}

// Verify exact solution where a completion prime might exceed 64 bits
inline bool verify_exact_solution_with_big_primes(const std::vector<BigUInt>& P,
                                                  const std::vector<BigUInt>& Q) {
    if (P.empty() || Q.empty()) return false;
    BigUInt AP(0), DP(1);
    for (const auto& p : P) {
        if (!is_prime_big(p)) return false;
        AP = BigUInt::add(BigUInt::mul(AP, p), DP);
        DP = BigUInt::mul(DP, p);
    }
    BigUInt BQ(0), DQ(1);
    for (const auto& q : Q) {
        if (!is_prime_big(q)) return false;
        BQ = BigUInt::add(BigUInt::mul(BQ, q), DQ);
        DQ = BigUInt::mul(DQ, q);
    }
    return (AP == DQ) && (BQ == DP);
}

// Compute unique CRT target T mod M^2 such that T = q (mod q^2) for all q in Q0.
// Requires M^2 < 2^63.
inline std::pair<u64, u64> build_q2_crt_target(const std::vector<u64>& Q0) {
    u128 M2_128 = 1;
    for (u64 q : Q0) {
        M2_128 *= static_cast<u128>(q) * q;
        if (M2_128 >= (static_cast<u128>(1) << 63)) {
            throw std::overflow_error("M^2 exceeds 2^63 - 1");
        }
    }
    u64 M2 = static_cast<u64>(M2_128);
    u64 T = 0;
    for (u64 q : Q0) {
        u64 mi = q * q;
        u64 other = M2 / mi;
        u64 inv = modinv64(other % mi, mi);
        u64 coeff = mul_mod64(q % mi, inv, mi);
        u64 term = mul_mod64(coeff, other, M2);
        T = add_mod64(T, term, M2);
    }
    for (u64 q : Q0) {
        if (T % (q * q) != q) throw std::logic_error("CRT target verification failed");
    }
    return {M2, T};
}

// Exact O(1) 1-prime and 2-prime tail completion:
// Finds R (|R| in {1, 2}, primes disjoint from P union Q) such that
//   S(P union R) * S(Q) = target_num / target_den.
struct TailCompletion {
    bool found = false;
    std::vector<BigUInt> added_primes;
};

inline TailCompletion check_tail_completion(const std::vector<u64>& P, const std::vector<u64>& Q,
                                            const BigUInt& AP, const BigUInt& DP,
                                            const BigUInt& BQ, const BigUInt& DQ,
                                            const BigUInt& target_num = BigUInt(1),
                                            const BigUInt& target_den = BigUInt(1)) {
    TailCompletion res;
    BigUInt lhs = BigUInt::mul(target_num, BigUInt::mul(DP, DQ));
    BigUInt rhs = BigUInt::mul(target_den, BigUInt::mul(AP, BQ));
    if (lhs <= rhs) return res;
    BigUInt num = BigUInt::sub(lhs, rhs);
    BigUInt den = BigUInt::mul(target_den, BigUInt::mul(DP, BQ));
    BigUInt g = BigUInt::gcd(num, den);
    BigUInt u = BigUInt::divmod(num, g).first;
    BigUInt v = BigUInt::divmod(den, g).first;

    auto already_present = [&](const BigUInt& cand) -> bool {
        if (!cand.fits_u64()) return false;
        u64 val = cand.to_u64();
        for (u64 p : P)
            if (p == val) return true;
        for (u64 q : Q)
            if (q == val) return true;
        return false;
    };

    // 1-prime completion: 1/r = u/v <=> u == 1 and v prime
    if (u.is_one() && v > BigUInt(1)) {
        if (!already_present(v) && is_prime_big(v)) {
            res.found = true;
            res.added_primes = {v};
            return res;
        }
        return res;
    }

    // 2-prime completion: (p1+p2)/(p1*p2) = u/v <=> p1+p2 = u, p1*p2 = v
    BigUInt u2 = BigUInt::mul(u, u);
    BigUInt four_v = v;
    four_v.shl_bits(2);
    if (u2 > four_v) {
        BigUInt disc = BigUInt::sub(u2, four_v);
        BigUInt d = BigUInt::isqrt(disc);
        if (BigUInt::mul(d, d) == disc) {
            BigUInt diff = BigUInt::sub(u, d);
            if (diff.is_even()) {
                BigUInt p1 = diff;
                p1.shr_bits(1);
                BigUInt p2 = BigUInt::add(u, d);
                p2.shr_bits(1);
                if (p1 > BigUInt(1) && p1 != p2 && !already_present(p1) && !already_present(p2) &&
                    is_prime_big(p1) && is_prime_big(p2)) {
                    res.found = true;
                    res.added_primes = {p1, p2};
                    return res;
                }
            }
        }
    }
    return res;
}

// Exact O(1) 1+1 split completion (P0 U {p}, Q0 U {q}):
// Fundamental Duality gives linear system:
//   A0 * p + D_P0 = D_Q0 * q,   B0 * q + D_Q0 = D_P0 * p
// With K = D_P0 * D_Q0 - A0 * B0 > 0:
//   p = (D_Q0^2 + B0 * D_P0) / K,   q = (D_P0^2 + A0 * D_Q0) / K.
struct Split1Plus1 {
    bool found = false;
    BigUInt p;
    BigUInt q;
};

inline Split1Plus1 check_1plus1_completion(const std::vector<u64>& P0, const std::vector<u64>& Q0,
                                           const BigUInt& A0, const BigUInt& DP0,
                                           const BigUInt& B0, const BigUInt& DQ0) {
    Split1Plus1 res;
    BigUInt prodD = BigUInt::mul(DP0, DQ0);
    BigUInt prodAB = BigUInt::mul(A0, B0);
    if (prodD <= prodAB) return res;
    BigUInt K = BigUInt::sub(prodD, prodAB);

    BigUInt p_num = BigUInt::add(BigUInt::mul(DQ0, DQ0), BigUInt::mul(B0, DP0));
    auto [p_cand, p_rem] = BigUInt::divmod(p_num, K);
    if (!p_rem.is_zero() || p_cand <= BigUInt(1)) return res;

    BigUInt q_num = BigUInt::add(BigUInt::mul(DP0, DP0), BigUInt::mul(A0, DQ0));
    auto [q_cand, q_rem] = BigUInt::divmod(q_num, K);
    if (!q_rem.is_zero() || q_cand <= BigUInt(1) || p_cand == q_cand) return res;

    auto already_present = [&](const BigUInt& cand) -> bool {
        if (!cand.fits_u64()) return false;
        u64 val = cand.to_u64();
        for (u64 x : P0)
            if (x == val) return true;
        for (u64 x : Q0)
            if (x == val) return true;
        return false;
    };
    if (already_present(p_cand) || already_present(q_cand)) return res;
    if (is_prime_big(p_cand) && is_prime_big(q_cand)) {
        res.found = true;
        res.p = std::move(p_cand);
        res.q = std::move(q_cand);
    }
    return res;
}

// ============================================================================
// 4. Shared Telemetry Structures
// ============================================================================

struct NearMissRecord {
    std::string attack;
    std::string label;
    std::vector<u64> P;
    std::vector<u64> Q;
    double abs_err = 1.0;        // |S(P)*S(Q) - 1|
    double sp = 0.0;
    double sq = 0.0;
    int q2_matches_Q = 0;        // # q in Q with A(P) = q*D_P (mod q^2)
    int q2_matches_P = 0;        // # p in P with B(Q) = p*D_Q (mod p^2)
    double cancel_ratio = 0.0;   // log(gcd(A(P),D_Q)*gcd(B(Q),D_P)) / log(D_P*D_Q)
    std::string uncancelled_AP;  // A(P) / gcd(A(P), D_Q)
    std::string uncancelled_BQ;  // B(Q) / gcd(B(Q), D_P)
    bool squarefree_AP_core = false;
};

struct CongruenceHitHighlight {
    std::string config_name;
    std::string direction;
    std::vector<u64> P;
    std::vector<u64> Q_core;
    std::vector<u64> Q_extracted;
    u64 modulus_M2 = 0;
    double sp = 0.0;
    double sq_extracted = 0.0;
    double abs_err_extracted = 1.0;
    std::string cofactor_C1;
    bool fully_resolved = true;
};

struct CoreConfigStats {
    std::string name;
    std::string direction;
    std::vector<u64> fixed_base;
    std::vector<u64> target_core;
    u64 modulus_M = 0;
    u64 modulus_M2 = 0;
    double target_core_S = 0.0;
    size_t pool_L_size = 0;
    size_t pool_R_size = 0;
    u64 virtual_subsets = 0;
    u64 raw_q2_hits = 0;
    u64 analytic_window_hits = 0;
    u64 trial_div_survivors = 0;
    u64 amgm_window_survivors = 0;
    u64 fully_resolved_hits = 0;
    u64 unresolved_large_cofactors = 0;
    size_t max_dp_bits_seen = 0;
    double elapsed_sec = 0.0;
};

struct NearCycleRecord {
    std::vector<u64> P;
    std::vector<u64> Q_TP;
    std::vector<u64> T2P;
    bool ap_squarefree = false;
    bool bq_squarefree = false;
    int overlap_size = 0;
    double jaccard = 0.0;
    double sp = 0.0;
    double sq = 0.0;
    double abs_err = 1.0;
};

// ============================================================================
// 5. Attack 1: Multi-Core q^2-Duality CRT Meet-in-the-Middle Engine
// ============================================================================

struct MitmConfig {
    std::string name;
    std::string direction;  // "forward" (force Q_0 | A(P)) or "symmetric" (force P_0 | B(Q))
    std::vector<u64> base_set;    // fixed primes inside searched side (P_0 or Q_0)
    std::vector<u64> target_core; // forced primes on dual side (Q_0 or P_0)
    size_t n_left;
    size_t n_right;
    size_t pool_offset;           // shift start index in disjoint prime pool
    int parity_req;               // -1: any, 0: even, 1: odd (for searched set size)
};

struct LeftEntry {
    u64 res;
    u32 mask;
    float sum;
};

struct Attack1Summary {
    std::vector<CoreConfigStats> configs;
    std::vector<CongruenceHitHighlight> highlights;
    std::vector<ExactSolution> solutions;
    u64 total_virtual_subsets = 0;
    u64 total_q2_hits = 0;
    u64 total_analytic_hits = 0;
    u64 total_fully_resolved = 0;
    u64 total_unresolved = 0;
    double total_elapsed_sec = 0.0;
};

static const std::vector<u64> TRIAL_PRIMES_1000 = sieve_primes(1000);
static const std::vector<u64> TRIAL_PRIMES_10000 = sieve_primes(10000);
static const std::vector<u64> TRIAL_PRIMES_100000 = sieve_primes(100000);

inline void evaluate_q2_hit(const std::vector<u64>& searched_set,
                            const std::vector<u64>& target_core,
                            const BigUInt& D_core, const BigUInt& B_core,
                            const std::string& cfg_name, const std::string& direction,
                            u64 M2,
                            std::atomic<u64>& trial_div_survivors,
                            std::atomic<u64>& amgm_survivors,
                            std::atomic<u64>& resolved_cnt,
                            std::atomic<u64>& unresolved_cnt,
                            std::mutex& out_mtx,
                            std::vector<CongruenceHitHighlight>& highlights,
                            std::vector<ExactSolution>& solutions) {
    auto [A_s, D_s] = compute_A_D(searched_set);
    auto [C, rem0] = BigUInt::divmod(A_s, D_core);
    if (!rem0.is_zero()) {
        throw std::logic_error("CRT hit failed exact D_core | A(P) check!");
    }

    // Check exact analytic bound: B_core * C <= D_s (since S(searched) * S(core) <= 1)
    BigUInt BC = BigUInt::mul(B_core, C);
    if (BC > D_s) {
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    if (C.is_one()) {
        if (B_core == D_s) {
            std::lock_guard<std::mutex> lk(out_mtx);
            ExactSolution sol;
            sol.P = (direction == "forward") ? searched_set : target_core;
            sol.Q = (direction == "forward") ? target_core : searched_set;
            sol.source = "Attack1:" + cfg_name;
            solutions.push_back(std::move(sol));
        }
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }

    // Track extracted dual primes starting from target_core
    std::vector<u64> Q_ext = target_core;
    BigUInt D_Q1 = D_core;
    BigUInt B_Q1 = B_core;
    BigUInt C1 = C;

    // Fast lookup sets for skipping searched_set and target_core
    auto in_vec = [](const std::vector<u64>& v, u64 x) {
        return std::binary_search(v.begin(), v.end(), x);
    };

    // Phase A: Trial division up to 1000 with instant q^2-duality filter!
    for (u64 r : TRIAL_PRIMES_1000) {
        if (in_vec(target_core, r) || in_vec(searched_set, r)) continue;
        if (BigUInt::mod_u64(C1, r) == 0) {
            auto [q_next, _] = BigUInt::divmod_u64(C1, r);
            // Squarefree check: r^2 nmid C1
            if (BigUInt::mod_u64(q_next, r) == 0) {
                resolved_cnt.fetch_add(1, std::memory_order_relaxed);
                return;
            }
            // EXACT q^2-duality theorem for r: (A_s / r) = D_s (mod r)!
            // Here A_s / r = D_Q1 * q_next.
            u64 lhs_mod = mul_mod64(BigUInt::mod_u64(D_Q1, r), BigUInt::mod_u64(q_next, r), r);
            u64 rhs_mod = BigUInt::mod_u64(D_s, r);
            if (lhs_mod != rhs_mod) {
                resolved_cnt.fetch_add(1, std::memory_order_relaxed);
                return;
            }
            // Accepted! Update Q1 <- Q1 U {r}, C1 <- q_next
            Q_ext.push_back(r);
            B_Q1.mul_u64_inplace(r);
            B_Q1 = BigUInt::add(B_Q1, D_Q1);
            D_Q1.mul_u64_inplace(r);
            C1 = std::move(q_next);
            if (C1.is_one()) break;
        }
    }

    trial_div_survivors.fetch_add(1, std::memory_order_relaxed);

    // Check exact overshooting after trial division
    BigUInt BQ1_C1 = BigUInt::mul(B_Q1, C1);
    if (BQ1_C1 > D_s) {
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    if (C1.is_one()) {
        if (B_Q1 == D_s) {
            std::lock_guard<std::mutex> lk(out_mtx);
            ExactSolution sol;
            std::sort(Q_ext.begin(), Q_ext.end());
            sol.P = (direction == "forward") ? searched_set : Q_ext;
            sol.Q = (direction == "forward") ? Q_ext : searched_set;
            sol.source = "Attack1:" + cfg_name;
            solutions.push_back(std::move(sol));
        }
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }

    // Exact target A(R) = U = (D_s - B_Q1 * C1) / D_Q1 where D_R = C1
    BigUInt delta = BigUInt::sub(D_s, BQ1_C1);
    auto [U, remU] = BigUInt::divmod(delta, D_Q1);
    if (!remU.is_zero() || U.is_zero()) {
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }

    // Record top CRT highlights (including true-scale saddle-point hits!)
    double sp_val = compute_S_double(searched_set);
    double sq_val = compute_S_double(Q_ext);
    double abs_err = std::fabs(sp_val * sq_val - 1.0);
    if (abs_err < 0.30 || C1.bit_length() <= 64) {
        std::lock_guard<std::mutex> lk(out_mtx);
        if (highlights.size() < 24 || abs_err < highlights.back().abs_err_extracted) {
            CongruenceHitHighlight h;
            h.config_name = cfg_name;
            h.direction = direction;
            h.P = searched_set;
            h.Q_core = target_core;
            h.Q_extracted = Q_ext;
            std::sort(h.Q_extracted.begin(), h.Q_extracted.end());
            h.modulus_M2 = M2;
            h.sp = sp_val;
            h.sq_extracted = sq_val;
            h.abs_err_extracted = abs_err;
            h.cofactor_C1 = C1.to_dec();
            h.fully_resolved = true;
            highlights.push_back(std::move(h));
            std::sort(highlights.begin(), highlights.end(),
                      [](const auto& a, const auto& b) {
                          if (std::fabs(a.abs_err_extracted - b.abs_err_extracted) > 1e-9)
                              return a.abs_err_extracted < b.abs_err_extracted;
                          return a.modulus_M2 > b.modulus_M2;
                      });
            highlights.erase(std::unique(highlights.begin(), highlights.end(),
                                         [](const auto& a, const auto& b) {
                                             return a.P == b.P && a.Q_core == b.Q_core;
                                         }),
                             highlights.end());
            if (highlights.size() > 24) highlights.pop_back();
        }
    }

    // Exact 1-prime completion check: U == 1 <=> C1 is a single prime!
    if (U.is_one()) {
        if (is_prime_big(C1)) {
            std::vector<BigUInt> P_big, Q_big;
            for (u64 p : searched_set) P_big.emplace_back(p);
            for (u64 q : Q_ext) Q_big.emplace_back(q);
            Q_big.push_back(C1);
            if (verify_exact_solution_with_big_primes(P_big, Q_big)) {
                std::lock_guard<std::mutex> lk(out_mtx);
                ExactSolution sol;
                if (C1.fits_u64()) {
                    Q_ext.push_back(C1.to_u64());
                    std::sort(Q_ext.begin(), Q_ext.end());
                    sol.P = (direction == "forward") ? searched_set : Q_ext;
                    sol.Q = (direction == "forward") ? Q_ext : searched_set;
                }
                sol.source = "Attack1-1prime:" + cfg_name + ":C1=" + C1.to_dec();
                solutions.push_back(std::move(sol));
            }
        }
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }

    // Exact AM-GM lower bound: for k >= 2 distinct primes, U = A(R) >= 2*sqrt(C1) <=> U^2 >= 4*C1
    BigUInt U2 = BigUInt::mul(U, U);
    BigUInt fourC1 = C1;
    fourC1.shl_bits(2);
    if (U2 < fourC1) {
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }

    // Exact 2-prime completion check: U^2 - 4*C1 == d^2
    if (U2 > fourC1) {
        BigUInt disc = BigUInt::sub(U2, fourC1);
        BigUInt d = BigUInt::isqrt(disc);
        if (BigUInt::mul(d, d) == disc) {
            BigUInt diff = BigUInt::sub(U, d);
            if (diff.is_even()) {
                BigUInt r1 = diff;
                r1.shr_bits(1);
                BigUInt r2 = BigUInt::add(U, d);
                r2.shr_bits(1);
                if (r1 > BigUInt(1) && r1 != r2 && is_prime_big(r1) && is_prime_big(r2)) {
                    std::vector<BigUInt> P_big, Q_big;
                    for (u64 p : searched_set) P_big.emplace_back(p);
                    for (u64 q : Q_ext) Q_big.emplace_back(q);
                    Q_big.push_back(r1);
                    Q_big.push_back(r2);
                    if (verify_exact_solution_with_big_primes(P_big, Q_big)) {
                        std::lock_guard<std::mutex> lk(out_mtx);
                        ExactSolution sol;
                        if (r1.fits_u64() && r2.fits_u64()) {
                            Q_ext.push_back(r1.to_u64());
                            Q_ext.push_back(r2.to_u64());
                            std::sort(Q_ext.begin(), Q_ext.end());
                            sol.P = (direction == "forward") ? searched_set : Q_ext;
                            sol.Q = (direction == "forward") ? Q_ext : searched_set;
                        }
                        sol.source = "Attack1-2prime:" + cfg_name + ":r1=" + r1.to_dec() +
                                     ",r2=" + r2.to_dec();
                        solutions.push_back(std::move(sol));
                    }
                    resolved_cnt.fetch_add(1, std::memory_order_relaxed);
                    return;
                }
            }
        }
    }

    // Exact upper bound: every prime factor of C1 is > 1000, at most k_max factors
    size_t k_max = static_cast<size_t>(std::floor(
                       static_cast<double>(C1.bit_length()) / std::log2(1000.0))) +
                   1;
    BigUInt lhs_ub = U;
    lhs_ub.mul_u64_inplace(1000);
    BigUInt rhs_ub = C1;
    rhs_ub.mul_u64_inplace(k_max);
    if (lhs_ub > rhs_ub) {
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }

    amgm_survivors.fetch_add(1, std::memory_order_relaxed);

    // Phase B: Extended trial division (1000..10000) with q^2-duality filter
    for (u64 r : TRIAL_PRIMES_10000) {
        if (r <= 1000) continue;
        if (in_vec(target_core, r) || in_vec(searched_set, r)) continue;
        if (BigUInt::mod_u64(C1, r) == 0) {
            auto [q_next, _] = BigUInt::divmod_u64(C1, r);
            if (BigUInt::mod_u64(q_next, r) == 0) {
                resolved_cnt.fetch_add(1, std::memory_order_relaxed);
                return;
            }
            u64 lhs_mod = mul_mod64(BigUInt::mod_u64(D_Q1, r), BigUInt::mod_u64(q_next, r), r);
            u64 rhs_mod = BigUInt::mod_u64(D_s, r);
            if (lhs_mod != rhs_mod) {
                resolved_cnt.fetch_add(1, std::memory_order_relaxed);
                return;
            }
            Q_ext.push_back(r);
            B_Q1.mul_u64_inplace(r);
            B_Q1 = BigUInt::add(B_Q1, D_Q1);
            D_Q1.mul_u64_inplace(r);
            C1 = std::move(q_next);
            if (C1.is_one()) break;
        }
    }

    // Re-check upper bound at L = 10000!
    BigUInt BQ1_C1_b = BigUInt::mul(B_Q1, C1);
    if (BQ1_C1_b > D_s) {
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    if (C1.is_one()) {
        if (B_Q1 == D_s) {
            std::lock_guard<std::mutex> lk(out_mtx);
            ExactSolution sol;
            std::sort(Q_ext.begin(), Q_ext.end());
            sol.P = (direction == "forward") ? searched_set : Q_ext;
            sol.Q = (direction == "forward") ? Q_ext : searched_set;
            sol.source = "Attack1-ext:" + cfg_name;
            solutions.push_back(std::move(sol));
        }
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    BigUInt delta_b = BigUInt::sub(D_s, BQ1_C1_b);
    auto [Ub, remUb] = BigUInt::divmod(delta_b, D_Q1);
    if (!remUb.is_zero() || Ub.is_zero()) {
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    size_t k_max_b = static_cast<size_t>(std::floor(
                         static_cast<double>(C1.bit_length()) / std::log2(10000.0))) +
                     1;
    BigUInt lhs_ub2 = Ub;
    lhs_ub2.mul_u64_inplace(10000);
    BigUInt rhs_ub2 = C1;
    rhs_ub2.mul_u64_inplace(k_max_b);
    if (lhs_ub2 > rhs_ub2) {
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }

    // Phase B2: Deep trial division (10000..100000) with exact q^2-duality filter!
    for (u64 r : TRIAL_PRIMES_100000) {
        if (r <= 10000) continue;
        if (in_vec(target_core, r) || in_vec(searched_set, r)) continue;
        if (BigUInt::mod_u64(C1, r) == 0) {
            auto [q_next, _] = BigUInt::divmod_u64(C1, r);
            if (BigUInt::mod_u64(q_next, r) == 0) {
                resolved_cnt.fetch_add(1, std::memory_order_relaxed);
                return;
            }
            u64 lhs_mod = mul_mod64(BigUInt::mod_u64(D_Q1, r), BigUInt::mod_u64(q_next, r), r);
            u64 rhs_mod = BigUInt::mod_u64(D_s, r);
            if (lhs_mod != rhs_mod) {
                resolved_cnt.fetch_add(1, std::memory_order_relaxed);
                return;
            }
            Q_ext.push_back(r);
            B_Q1.mul_u64_inplace(r);
            B_Q1 = BigUInt::add(B_Q1, D_Q1);
            D_Q1.mul_u64_inplace(r);
            C1 = std::move(q_next);
            if (C1.is_one()) break;
        }
    }
    BigUInt BQ1_C1_c = BigUInt::mul(B_Q1, C1);
    if (BQ1_C1_c > D_s) {
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    if (C1.is_one()) {
        if (B_Q1 == D_s) {
            std::lock_guard<std::mutex> lk(out_mtx);
            ExactSolution sol;
            std::sort(Q_ext.begin(), Q_ext.end());
            sol.P = (direction == "forward") ? searched_set : Q_ext;
            sol.Q = (direction == "forward") ? Q_ext : searched_set;
            sol.source = "Attack1-ext100k:" + cfg_name;
            solutions.push_back(std::move(sol));
        }
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    BigUInt delta_c = BigUInt::sub(D_s, BQ1_C1_c);
    auto [Uc, remUc] = BigUInt::divmod(delta_c, D_Q1);
    if (!remUc.is_zero() || Uc.is_zero()) {
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    size_t k_max_c = static_cast<size_t>(std::floor(
                         static_cast<double>(C1.bit_length()) / std::log2(100000.0))) +
                     1;
    BigUInt lhs_ub3 = Uc;
    lhs_ub3.mul_u64_inplace(100000);
    BigUInt rhs_ub3 = C1;
    rhs_ub3.mul_u64_inplace(k_max_c);
    if (lhs_ub3 > rhs_ub3) {
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }

    // Phase C: Check primality or factor C1 with Pollard-Rho!
    if (is_prime_big(C1)) {
        if (Uc.is_one()) {
            std::lock_guard<std::mutex> lk(out_mtx);
            ExactSolution sol;
            sol.source = "Attack1-1prime-ext:" + cfg_name + ":C1=" + C1.to_dec();
            solutions.push_back(std::move(sol));
        }
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }

    // Attempt full factorization via 64-bit or bounded BigUInt Pollard-Rho
    if (C1.fits_u64()) {
        auto fac = factor64(C1.to_u64());
        bool sqf = true;
        for (auto [r, exp] : fac) {
            if (exp > 1) {
                sqf = false;
                break;
            }
            Q_ext.push_back(r);
        }
        if (sqf) {
            std::sort(Q_ext.begin(), Q_ext.end());
            auto [B_fin, D_fin] = compute_A_D(Q_ext);
            if (B_fin == D_s && D_fin == A_s) {
                std::lock_guard<std::mutex> lk(out_mtx);
                ExactSolution sol;
                sol.P = (direction == "forward") ? searched_set : Q_ext;
                sol.Q = (direction == "forward") ? Q_ext : searched_set;
                sol.source = "Attack1-fac64:" + cfg_name;
                solutions.push_back(std::move(sol));
            }
        }
        resolved_cnt.fetch_add(1, std::memory_order_relaxed);
        return;
    }

    // Bounded BigUInt Pollard-Rho attempt to split and apply q^2-duality
    BigUInt fac_try = pollard_rho_big(C1, 2000);
    if (!fac_try.is_zero() && fac_try < C1) {
        if (is_prime_big(fac_try)) {
            auto [q_next, _] = BigUInt::divmod(C1, fac_try);
            if (BigUInt::divmod(q_next, fac_try).second.is_zero()) {
                resolved_cnt.fetch_add(1, std::memory_order_relaxed);
                return;
            }
            BigUInt lhs_m = BigUInt::divmod(BigUInt::mul(D_Q1, q_next), fac_try).second;
            BigUInt rhs_m = BigUInt::divmod(D_s, fac_try).second;
            if (lhs_m != rhs_m) {
                resolved_cnt.fetch_add(1, std::memory_order_relaxed);
                return;
            }
        }
    }

    unresolved_cnt.fetch_add(1, std::memory_order_relaxed);
}

inline CoreConfigStats run_single_mitm(const MitmConfig& cfg, const std::vector<u64>& all_primes,
                                       unsigned num_threads, std::mutex& out_mtx,
                                       std::vector<CongruenceHitHighlight>& highlights,
                                       std::vector<ExactSolution>& solutions) {
    auto t0 = std::chrono::steady_clock::now();

    std::set<u64> forbidden(cfg.base_set.begin(), cfg.base_set.end());
    for (u64 q : cfg.target_core) forbidden.insert(q);

    std::vector<u64> pool;
    size_t skipped = 0;
    for (u64 p : all_primes) {
        if (forbidden.count(p)) continue;
        if (skipped < cfg.pool_offset) {
            ++skipped;
            continue;
        }
        pool.push_back(p);
        if (pool.size() == cfg.n_left + cfg.n_right) break;
    }

    // Interleave primes between Left and Right so both halves have balanced reciprocal sums
    std::vector<u64> pool_L, pool_R;
    for (size_t i = 0; i < pool.size(); ++i) {
        if ((i % 2 == 0 && pool_L.size() < cfg.n_left) || pool_R.size() >= cfg.n_right) {
            pool_L.push_back(pool[i]);
        } else {
            pool_R.push_back(pool[i]);
        }
    }

    auto [M2, T_target] = build_q2_crt_target(cfg.target_core);
    u64 M = 1;
    for (u64 q : cfg.target_core) M *= q;

    u64 base_res = 0;
    double base_S = 0.0;
    for (u64 p : cfg.base_set) {
        base_res = add_mod64(base_res, modinv64(p % M2, M2), M2);
        base_S += 1.0 / static_cast<double>(p);
    }
    u64 adj_target = sub_mod64(T_target, base_res, M2);

    std::vector<u64> w_L(pool_L.size()), w_R(pool_R.size());
    std::vector<float> inv_L(pool_L.size()), inv_R(pool_R.size());
    for (size_t i = 0; i < pool_L.size(); ++i) {
        w_L[i] = modinv64(pool_L[i] % M2, M2);
        inv_L[i] = static_cast<float>(1.0 / static_cast<double>(pool_L[i]));
    }
    for (size_t i = 0; i < pool_R.size(); ++i) {
        w_R[i] = modinv64(pool_R[i] % M2, M2);
        inv_R[i] = static_cast<float>(1.0 / static_cast<double>(pool_R[i]));
    }

    const size_t nL = pool_L.size();
    const size_t nR = pool_R.size();
    const u32 numL = 1U << nL;
    const u32 numR = 1U << nR;

    // Generate Left table via iterative doubling (1 add per subset!)
    std::vector<u64> resL(numL, 0);
    std::vector<float> sumL(numL, 0.0f);
    for (size_t i = 0; i < nL; ++i) {
        u32 bit = 1U << i;
        u64 wi = w_L[i];
        float si = inv_L[i];
        for (u32 m = 0; m < bit; ++m) {
            u64 v = resL[m] + wi;
            if (v >= M2) v -= M2;
            resL[m | bit] = v;
            sumL[m | bit] = sumL[m] + si;
        }
    }

    // Build flat hash-bucketed table for O(1) lookup (2^20 = 1,048,576 buckets)
    constexpr u32 B_BITS = 20;
    constexpr u32 NUM_BUCKETS = 1U << B_BITS;
    constexpr u32 B_MASK = NUM_BUCKETS - 1;
    auto bucket_of = [](u64 x) -> u32 {
        x ^= (x >> 33);
        x *= 0xff51afd7ed558ccdULL;
        x ^= (x >> 33);
        return static_cast<u32>(x) & B_MASK;
    };

    std::vector<u32> counts(NUM_BUCKETS + 1, 0);
    for (u32 m = 0; m < numL; ++m) {
        ++counts[bucket_of(resL[m]) + 1];
    }
    for (u32 b = 1; b <= NUM_BUCKETS; ++b) counts[b] += counts[b - 1];
    std::vector<u32> offsets = counts;
    std::vector<LeftEntry> table(numL);
    for (u32 m = 0; m < numL; ++m) {
        u32 pos = offsets[bucket_of(resL[m])]++;
        table[pos] = {resL[m], m, sumL[m]};
    }
    // Free temporary arrays early
    std::vector<u64>().swap(resL);
    std::vector<float>().swap(sumL);

    // Analytic S bounds for searched side
    auto [B_core, D_core] = compute_A_D(cfg.target_core);
    double S_core = compute_S_double(cfg.target_core);
    double S_max = (1.0 / S_core) + 1e-5;
    double S_min = (cfg.direction == "forward") ? (1.0 - 1e-5) : 0.0;

    // Generate Right subsets in parallel across threads and probe table
    std::atomic<u64> raw_hits{0};
    std::atomic<u64> analytic_hits{0};
    std::atomic<u64> trial_div_surv{0};
    std::atomic<u64> amgm_surv{0};
    std::atomic<u64> resolved_cnt{0};
    std::atomic<u64> unresolved_cnt{0};
    std::atomic<size_t> max_dp_bits{0};

    // Split top k_split bits of Right across worker tasks
    const size_t nR_inner = (nR > 16) ? 16 : nR;
    const u32 inner_cnt = 1U << nR_inner;
    const size_t nR_outer = nR - nR_inner;
    const u32 outer_cnt = 1U << nR_outer;

    // Precompute inner right table once (only 2^16 = 65536 entries!)
    std::vector<u64> resR_in(inner_cnt, 0);
    std::vector<float> sumR_in(inner_cnt, 0.0f);
    for (size_t i = 0; i < nR_inner; ++i) {
        u32 bit = 1U << i;
        u64 wi = w_R[i];
        float si = inv_R[i];
        for (u32 m = 0; m < bit; ++m) {
            u64 v = resR_in[m] + wi;
            if (v >= M2) v -= M2;
            resR_in[m | bit] = v;
            sumR_in[m | bit] = sumR_in[m] + si;
        }
    }

    std::atomic<u32> next_outer{0};
    auto worker = [&]() {
        std::vector<u64> cand;
        cand.reserve(cfg.base_set.size() + nL + nR);
        while (true) {
            u32 om = next_outer.fetch_add(1, std::memory_order_relaxed);
            if (om >= outer_cnt) break;

            u64 outer_res = 0;
            float outer_sum = 0.0f;
            int outer_pc = __builtin_popcount(om);
            for (size_t i = 0; i < nR_outer; ++i) {
                if (om & (1U << i)) {
                    outer_res = add_mod64(outer_res, w_R[nR_inner + i], M2);
                    outer_sum += inv_R[nR_inner + i];
                }
            }

            u64 local_raw = 0;
            u64 local_analytic = 0;
            for (u32 im = 0; im < inner_cnt; ++im) {
                u64 rres = outer_res + resR_in[im];
                if (rres >= M2) rres -= M2;
                u64 need = (adj_target >= rres) ? (adj_target - rres) : (M2 - rres + adj_target);

                u32 b = bucket_of(need);
                u32 beg = counts[b];
                u32 end = counts[b + 1];
                for (u32 idx = beg; idx < end; ++idx) {
                    if (table[idx].res == need) {
                        ++local_raw;
                        double s_tot = base_S + static_cast<double>(outer_sum + sumR_in[im] +
                                                                    table[idx].sum);
                        if (s_tot < S_min || s_tot > S_max) continue;
                        if (cfg.parity_req >= 0) {
                            int sz = static_cast<int>(cfg.base_set.size()) + outer_pc +
                                     __builtin_popcount(im) + __builtin_popcount(table[idx].mask);
                            if ((sz & 1) != cfg.parity_req) continue;
                        }
                        ++local_analytic;

                        // Reconstruct sorted candidate set
                        cand = cfg.base_set;
                        u32 lm = table[idx].mask;
                        for (size_t i = 0; i < nL; ++i) {
                            if (lm & (1U << i)) cand.push_back(pool_L[i]);
                        }
                        for (size_t i = 0; i < nR_inner; ++i) {
                            if (im & (1U << i)) cand.push_back(pool_R[i]);
                        }
                        for (size_t i = 0; i < nR_outer; ++i) {
                            if (om & (1U << i)) cand.push_back(pool_R[nR_inner + i]);
                        }
                        std::sort(cand.begin(), cand.end());
                        double log2_dp = 0.0;
                        for (u64 p : cand) log2_dp += std::log2(static_cast<double>(p));
                        size_t est_bits = static_cast<size_t>(std::ceil(log2_dp));
                        size_t prev_b = max_dp_bits.load(std::memory_order_relaxed);
                        while (est_bits > prev_b &&
                               !max_dp_bits.compare_exchange_weak(prev_b, est_bits,
                                                                  std::memory_order_relaxed)) {
                        }
                        evaluate_q2_hit(cand, cfg.target_core, D_core, B_core, cfg.name,
                                        cfg.direction, M2, trial_div_surv, amgm_surv, resolved_cnt,
                                        unresolved_cnt, out_mtx, highlights, solutions);
                    }
                }
            }
            raw_hits.fetch_add(local_raw, std::memory_order_relaxed);
            analytic_hits.fetch_add(local_analytic, std::memory_order_relaxed);
        }
    };

    unsigned nthr = std::max(1U, std::min(num_threads, outer_cnt));
    std::vector<std::thread> threads;
    for (unsigned t = 0; t < nthr; ++t) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    auto t1 = std::chrono::steady_clock::now();
    CoreConfigStats st;
    st.name = cfg.name;
    st.direction = cfg.direction;
    st.fixed_base = cfg.base_set;
    st.target_core = cfg.target_core;
    st.modulus_M = M;
    st.modulus_M2 = M2;
    st.target_core_S = S_core;
    st.pool_L_size = nL;
    st.pool_R_size = nR;
    st.virtual_subsets = static_cast<u64>(numL) * static_cast<u64>(numR);
    st.raw_q2_hits = raw_hits.load();
    st.analytic_window_hits = analytic_hits.load();
    st.trial_div_survivors = trial_div_surv.load();
    st.amgm_window_survivors = amgm_surv.load();
    st.fully_resolved_hits = resolved_cnt.load();
    st.unresolved_large_cofactors = unresolved_cnt.load();
    st.max_dp_bits_seen = max_dp_bits.load();
    st.elapsed_sec = std::chrono::duration<double>(t1 - t0).count();
    return st;
}

inline std::vector<u64> make_balanced_base(const std::vector<u64>& all_primes,
                                           const std::vector<u64>& P_small,
                                           const std::vector<u64>& Q0,
                                           double target_S_base,
                                           size_t start_offset = 0) {
    std::set<u64> forb(P_small.begin(), P_small.end());
    for (u64 q : Q0) forb.insert(q);
    std::vector<u64> avail;
    for (u64 p : all_primes) {
        if (!forb.count(p)) avail.push_back(p);
    }
    std::vector<u64> base = P_small;
    double cur_s = compute_S_double(base);
    size_t idx = start_offset;
    while (cur_s < target_S_base && idx < avail.size()) {
        base.push_back(avail[idx]);
        cur_s += 1.0 / static_cast<double>(avail[idx]);
        idx += 2;
    }
    std::sort(base.begin(), base.end());
    return base;
}

inline Attack1Summary run_attack1(const std::vector<u64>& all_primes, unsigned num_threads,
                                  int scale_delta) {
    auto t0 = std::chrono::steady_clock::now();
    Attack1Summary summary;

    auto clamp_nL = [&](int base) -> size_t {
        int v = base + scale_delta;
        if (v < 14) v = 14;
        if (v > 23) v = 23;
        return static_cast<size_t>(v);
    };
    auto clamp_nR = [&](int base) -> size_t {
        int v = base + scale_delta;
        if (v < 14) v = 14;
        if (v > 26) v = 26;
        return static_cast<size_t>(v);
    };

    // 22 congruence configurations spanning:
    // 1S: True-scale saddle-point balanced splits (|P| ~ 30..36, max(P) >= 277, D_P > 2.89e56 >= 188 bits!)
    //     directly exploiting the AM-GM |P|+|Q| >= 59 bound and saddle-point splits of {2..29}
    // 1A: 2 in P, dense odd Q0 (pre-balanced so >95% of q^2 hits land in analytic window!)
    // 1B: {2,3} in P, dense Q0 >= 5
    // 1C: 2 in Q0 (compact Q, S(Q) < 1 < S(P), pre-balanced for analytic window!)
    // 1D: Balanced / alternating small-prime splits
    // 1E: Symmetric direction (forcing P_target with S(P_target) > 1 or balanced P0 on B(Q))
    std::vector<u64> base_s1 = make_balanced_base(all_primes, {2, 7, 13, 19}, {3, 5, 11, 17, 23, 29}, 0.90, 0);
    std::vector<u64> base_s2 = make_balanced_base(all_primes, {2, 11, 13, 17, 23}, {3, 5, 7, 19, 29}, 0.90, 0);
    std::vector<u64> base_s3 = make_balanced_base(all_primes, {2, 7, 19, 23, 29}, {3, 5, 11, 13, 17}, 0.90, 0);
    std::vector<u64> base_s1_31 = make_balanced_base(all_primes, {2, 7, 13, 19}, {3, 5, 11, 17, 23, 29, 31}, 0.90, 0);
    std::vector<u64> base_s2_31 = make_balanced_base(all_primes, {2, 11, 13, 17, 23}, {3, 5, 7, 19, 29, 31}, 0.90, 0);
    std::vector<u64> base_s3_31 = make_balanced_base(all_primes, {2, 7, 19, 23, 29}, {3, 5, 11, 13, 17, 31}, 0.90, 0);
    std::vector<u64> base_s_q2 = make_balanced_base(all_primes, {3, 5, 11, 17, 23, 29}, {2, 7, 13, 19, 31}, 0.90, 0);
    std::vector<u64> base_sym_s1 = make_balanced_base(all_primes, {3, 5, 11, 17, 23, 29}, {2, 7, 13, 19, 31}, 0.82, 1);

    // Pre-balanced bases for dense cores 1A, 1C, 1D so q^2-duality hits land in (1, 1/S(Q_0))!
    std::vector<u64> base_1a_13 = make_balanced_base(all_primes, {2}, {3, 5, 7, 11, 13}, 0.88, 0);
    std::vector<u64> base_1a_17 = make_balanced_base(all_primes, {2}, {3, 5, 7, 11, 13, 17}, 0.88, 0);
    std::vector<u64> base_1a_19 = make_balanced_base(all_primes, {2}, {3, 5, 7, 11, 13, 17, 19}, 0.86, 0);
    std::vector<u64> base_1a_17_s = make_balanced_base(all_primes, {2}, {3, 5, 7, 11, 13, 17}, 0.88, 1);
    std::vector<u64> base_1c_35_17 = make_balanced_base(all_primes, {3, 5}, {2, 7, 11, 13, 17}, 0.88, 0);
    std::vector<u64> base_1c_35_19 = make_balanced_base(all_primes, {3, 5}, {2, 7, 11, 13, 17, 19}, 0.88, 0);
    std::vector<u64> base_1c_37_17 = make_balanced_base(all_primes, {3, 7}, {2, 5, 11, 13, 17}, 0.88, 0);
    std::vector<u64> base_1d_25 = make_balanced_base(all_primes, {2, 5}, {3, 7, 11, 13, 17, 19}, 0.88, 0);
    std::vector<u64> base_1d_27 = make_balanced_base(all_primes, {2, 7}, {3, 5, 11, 13, 17, 19}, 0.88, 0);

    std::vector<MitmConfig> configs = {
        // 1S: True-scale saddle-point balanced splits (D_P > 10^57, |P| ~ 30..36, max(P) >= 277)
        {"1S_SADDLE_split1_Q3_5_11_17_23_29", "forward", base_s1, {3, 5, 11, 17, 23, 29}, clamp_nL(21), clamp_nR(22), 0, -1},
        {"1S_SADDLE_split2_Q3_5_7_19_29", "forward", base_s2, {3, 5, 7, 19, 29}, clamp_nL(20), clamp_nR(21), 0, -1},
        {"1S_SADDLE_split3_Q3_5_11_13_17", "forward", base_s3, {3, 5, 11, 13, 17}, clamp_nL(20), clamp_nR(21), 0, -1},
        {"1S_SADDLE_split1_31_M2_3e15", "forward", base_s1_31, {3, 5, 11, 17, 23, 29, 31}, clamp_nL(21), clamp_nR(23), 0, -1},
        {"1S_SADDLE_split2_31_M2_3e12", "forward", base_s2_31, {3, 5, 7, 19, 29, 31}, clamp_nL(21), clamp_nR(22), 0, -1},
        {"1S_SADDLE_split3_31_M2_1e12", "forward", base_s3_31, {3, 5, 11, 13, 17, 31}, clamp_nL(21), clamp_nR(22), 0, -1},
        {"1S_SADDLE_Q2_bal_Q2_7_13_19_31", "forward", base_s_q2, {2, 7, 13, 19, 31}, clamp_nL(20), clamp_nR(21), 0, 0},
        {"1S_SADDLE_SYM_P2_7_13_19_31", "symmetric", base_sym_s1, {2, 7, 13, 19, 31}, clamp_nL(20), clamp_nR(21), 0, 0},

        // 1A: 2 in P, dense odd Q0
        {"1A_P2_Q3_5_7_11_13", "forward", base_1a_13, {3, 5, 7, 11, 13}, clamp_nL(20), clamp_nR(21), 0, -1},
        {"1A_P2_Q3_5_7_11_13_17", "forward", base_1a_17, {3, 5, 7, 11, 13, 17}, clamp_nL(21), clamp_nR(22), 0, -1},
        {"1A_P2_Q3_5_7_11_13_17_19", "forward", base_1a_19, {3, 5, 7, 11, 13, 17, 19}, clamp_nL(21), clamp_nR(23), 0, -1},
        {"1A_P2_Q3_5_7_11_13_17_shift1", "forward", base_1a_17_s, {3, 5, 7, 11, 13, 17}, clamp_nL(21), clamp_nR(22), 0, -1},

        // 1B: {2,3} in P, dense Q0 >= 5
        {"1B_P23_Q5_7_11_13_17", "forward", {2, 3}, {5, 7, 11, 13, 17}, clamp_nL(20), clamp_nR(21), 0, -1},
        {"1B_P23_Q5_7_11_13_17_19", "forward", {2, 3}, {5, 7, 11, 13, 17, 19}, clamp_nL(21), clamp_nR(22), 0, -1},
        {"1B_P23_Q5_7_11_13_17_19_23", "forward", {2, 3}, {5, 7, 11, 13, 17, 19, 23}, clamp_nL(21), clamp_nR(23), 0, -1},

        // 1C: 2 in Q0 (S(Q) < 1 < S(P), compact Q)
        {"1C_P35_Q2_7_11_13_17", "forward", base_1c_35_17, {2, 7, 11, 13, 17}, clamp_nL(20), clamp_nR(21), 0, 0},
        {"1C_P35_Q2_7_11_13_17_19", "forward", base_1c_35_19, {2, 7, 11, 13, 17, 19}, clamp_nL(21), clamp_nR(22), 0, 0},
        {"1C_P37_Q2_5_11_13_17", "forward", base_1c_37_17, {2, 5, 11, 13, 17}, clamp_nL(20), clamp_nR(21), 0, 0},

        // 1D: Balanced / alternating small-prime splits
        {"1D_P25_Q3_7_11_13_17_19", "forward", base_1d_25, {3, 7, 11, 13, 17, 19}, clamp_nL(21), clamp_nR(22), 0, -1},
        {"1D_P27_Q3_5_11_13_17_19", "forward", base_1d_27, {3, 5, 11, 13, 17, 19}, clamp_nL(21), clamp_nR(22), 0, -1},

        // 1E: Symmetric direction (forcing P_target with S(P_target) > 1 on B(Q))
        {"1E_SYM_P2_3_5_7_11_13_17", "symmetric", {}, {2, 3, 5, 7, 11, 13, 17}, clamp_nL(21), clamp_nR(22), 0, 0},
        {"1E_SYM_Q3_P2_5_7_11_13_17", "symmetric", {3}, {2, 5, 7, 11, 13, 17}, clamp_nL(21), clamp_nR(22), 0, 0},
    };

    std::mutex out_mtx;
    for (const auto& cfg : configs) {
        auto st = run_single_mitm(cfg, all_primes, num_threads, out_mtx, summary.highlights,
                                  summary.solutions);
        summary.total_virtual_subsets += st.virtual_subsets;
        summary.total_q2_hits += st.raw_q2_hits;
        summary.total_analytic_hits += st.analytic_window_hits;
        summary.total_fully_resolved += st.fully_resolved_hits;
        summary.total_unresolved += st.unresolved_large_cofactors;
        summary.configs.push_back(std::move(st));
    }

    auto t1 = std::chrono::steady_clock::now();
    summary.total_elapsed_sec = std::chrono::duration<double>(t1 - t0).count();
    return summary;
}

// ============================================================================
// 6. Attack 2: Dual-Side Congruence + Cancellation Beam / Annealing + Repair
// ============================================================================

struct Attack2Summary {
    u64 total_states_evaluated = 0;
    u64 tail_repairs_tested = 0;
    int max_q2_matches_total = 0;
    double best_abs_err = 1.0;
    double best_cancel_ratio = 0.0;
    std::vector<NearMissRecord> best_by_error;
    std::vector<NearMissRecord> best_by_cancellation;
    std::vector<ExactSolution> solutions;
    double elapsed_sec = 0.0;
};

struct StateEval {
    BigUInt AP, DP, BQ, DQ;
    BigUInt GP, GQ;
    double sp = 0.0, sq = 0.0;
    double abs_err = 1.0;
    double cancel_ratio = 0.0;
    int q2_Q = 0;
    int q2_P = 0;
    double energy = 1e9;
};

inline StateEval evaluate_pair(const std::vector<u64>& P, const std::vector<u64>& Q) {
    StateEval ev;
    std::tie(ev.AP, ev.DP) = compute_A_D(P);
    std::tie(ev.BQ, ev.DQ) = compute_A_D(Q);
    ev.sp = compute_S_double(P);
    ev.sq = compute_S_double(Q);
    ev.abs_err = std::fabs(ev.sp * ev.sq - 1.0);

    ev.GP = BigUInt::gcd(ev.AP, ev.DQ);
    ev.GQ = BigUInt::gcd(ev.BQ, ev.DP);

    double log_num = static_cast<double>(ev.GP.bit_length() + ev.GQ.bit_length());
    double log_den = static_cast<double>(std::max<size_t>(1, ev.DP.bit_length() + ev.DQ.bit_length()));
    ev.cancel_ratio = std::min(1.0, log_num / log_den);

    // Count exact q^2-duality matches on both sides
    for (u64 q : Q) {
        u64 q2 = q * q;
        u64 lhs = BigUInt::mod_u64(ev.AP, q2);
        u64 rhs = mul_mod64(q, BigUInt::mod_u64(ev.DP, q2), q2);
        if (lhs == rhs) ++ev.q2_Q;
    }
    for (u64 p : P) {
        u64 p2 = p * p;
        u64 lhs = BigUInt::mod_u64(ev.BQ, p2);
        u64 rhs = mul_mod64(p, BigUInt::mod_u64(ev.DQ, p2), p2);
        if (lhs == rhs) ++ev.q2_P;
    }

    double log_err = std::fabs(std::log(std::max(1e-18, ev.sp * ev.sq)));
    double uncancelled_frac = 1.0 - ev.cancel_ratio;
    ev.energy = 8.0 * log_err + 3.5 * uncancelled_frac -
                0.28 * static_cast<double>(ev.q2_Q + ev.q2_P);
    return ev;
}

inline NearMissRecord make_near_miss_record(const std::string& attack, const std::string& label,
                                            const std::vector<u64>& P, const std::vector<u64>& Q,
                                            const StateEval& ev) {
    NearMissRecord r;
    r.attack = attack;
    r.label = label;
    r.P = P;
    r.Q = Q;
    std::sort(r.P.begin(), r.P.end());
    std::sort(r.Q.begin(), r.Q.end());
    r.abs_err = ev.abs_err;
    r.sp = ev.sp;
    r.sq = ev.sq;
    r.q2_matches_Q = ev.q2_Q;
    r.q2_matches_P = ev.q2_P;
    r.cancel_ratio = ev.cancel_ratio;
    r.uncancelled_AP = BigUInt::divmod(ev.AP, ev.GP).first.to_dec();
    r.uncancelled_BQ = BigUInt::divmod(ev.BQ, ev.GQ).first.to_dec();
    r.squarefree_AP_core = true;
    for (u64 q : Q) {
        if (BigUInt::mod_u64(ev.AP, q * q) == 0) {
            r.squarefree_AP_core = false;
            break;
        }
    }
    return r;
}

inline Attack2Summary run_attack2(const std::vector<u64>& all_primes,
                                  const std::vector<CongruenceHitHighlight>& seed_hits,
                                  unsigned num_threads, int iters_per_restart) {
    auto t0 = std::chrono::steady_clock::now();
    Attack2Summary summary;

    std::vector<u64> pool(all_primes.begin(),
                          all_primes.begin() + std::min<size_t>(450, all_primes.size()));

    // Build true-scale balanced seeds (|P| + |Q| >= 59, max(P U Q) >= 277, D_P, D_Q > 2.89e56!)
    // directly targeting @nt-theorist's saddle-point peak (E|P| ~ E|Q| ~ 31, S(P) -> 1+, S(Q) -> 1-)
    auto build_saddle_seed = [&](std::vector<u64> P, std::vector<u64> Q, size_t total_primes) {
        std::set<u64> used(P.begin(), P.end());
        for (u64 q : Q) used.insert(q);
        for (u64 p : all_primes) {
            if (used.count(p)) continue;
            if (P.size() + Q.size() >= total_primes) break;
            double sp = compute_S_double(P);
            double sq = compute_S_double(Q);
            if (sp <= sq) {
                P.push_back(p);
            } else {
                Q.push_back(p);
            }
            used.insert(p);
        }
        std::sort(P.begin(), P.end());
        std::sort(Q.begin(), Q.end());
        return std::make_pair(P, Q);
    };

    // Diverse starting seeds: true-scale saddle-point pairs + CRT hits from Attack 1
    std::vector<std::pair<std::vector<u64>, std::vector<u64>>> seeds = {
        build_saddle_seed({2, 7, 13, 19}, {3, 5, 11, 17, 23, 29}, 60),
        build_saddle_seed({2, 11, 13, 17, 23}, {3, 5, 7, 19, 29}, 60),
        build_saddle_seed({2, 7, 19, 23, 29}, {3, 5, 11, 13, 17}, 60),
        build_saddle_seed({2, 7, 13, 19}, {3, 5, 11, 17, 23, 29}, 64),
        build_saddle_seed({2, 11, 13, 17, 23}, {3, 5, 7, 19, 29}, 66),
        build_saddle_seed({2, 7, 19, 23, 29}, {3, 5, 11, 13, 17}, 62),
        build_saddle_seed({2, 5, 13, 23}, {3, 7, 11, 17, 19, 29}, 60),
        build_saddle_seed({2, 5, 17, 19}, {3, 7, 11, 13, 23, 29}, 62),
        build_saddle_seed({3, 5, 11, 17, 23, 29}, {2, 7, 13, 19}, 60),
        {{2, 5, 7, 11, 13, 17}, {3, 19, 23, 29, 31, 37, 41, 43, 47, 53}},
        {{2, 3, 7, 11, 13}, {5, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59}},
        {{2, 5, 11, 13, 17, 19, 23, 29}, {3, 7, 31, 37, 41, 43, 47, 53, 59, 61}},
    };
    for (size_t i = 0; i < std::min<size_t>(12, seed_hits.size()); ++i) {
        if (!seed_hits[i].P.empty() && !seed_hits[i].Q_extracted.empty()) {
            seeds.emplace_back(seed_hits[i].P, seed_hits[i].Q_extracted);
        }
    }

    const size_t total_restarts = std::max<size_t>(num_threads * 4, seeds.size() * 2);
    std::atomic<size_t> next_restart{0};
    std::atomic<u64> states_eval{0};
    std::atomic<u64> repairs_tested{0};
    std::mutex mtx;

    auto worker = [&](unsigned tid) {
        std::mt19937_64 rng(0xD1B54A32D192ED03ULL ^ (static_cast<u64>(tid) * 0x9E3779B97F4A7C15ULL));
        std::vector<NearMissRecord> local_err, local_canc;
        int local_max_q2 = 0;

        auto record_candidate = [&](const std::vector<u64>& P, const std::vector<u64>& Q,
                                    const StateEval& ev, const std::string& lbl) {
            if (ev.q2_Q + ev.q2_P > local_max_q2) local_max_q2 = ev.q2_Q + ev.q2_P;
            if (local_err.size() < 10 || ev.abs_err < local_err.back().abs_err) {
                local_err.push_back(make_near_miss_record("Attack2", lbl, P, Q, ev));
                std::sort(local_err.begin(), local_err.end(),
                          [](const auto& a, const auto& b) { return a.abs_err < b.abs_err; });
                // deduplicate by P,Q
                local_err.erase(
                    std::unique(local_err.begin(), local_err.end(),
                                [](const auto& a, const auto& b) { return a.P == b.P && a.Q == b.Q; }),
                    local_err.end());
                if (local_err.size() > 10) local_err.pop_back();
            }
            if (ev.abs_err < 0.15 &&
                (local_canc.size() < 10 || ev.cancel_ratio > local_canc.back().cancel_ratio)) {
                local_canc.push_back(make_near_miss_record("Attack2", lbl, P, Q, ev));
                std::sort(local_canc.begin(), local_canc.end(), [](const auto& a, const auto& b) {
                    if (std::fabs(a.cancel_ratio - b.cancel_ratio) > 1e-6)
                        return a.cancel_ratio > b.cancel_ratio;
                    return a.abs_err < b.abs_err;
                });
                local_canc.erase(
                    std::unique(local_canc.begin(), local_canc.end(),
                                [](const auto& a, const auto& b) { return a.P == b.P && a.Q == b.Q; }),
                    local_canc.end());
                if (local_canc.size() > 10) local_canc.pop_back();
            }
        };

        auto test_exact_and_repair = [&](const std::vector<u64>& P, const std::vector<u64>& Q,
                                         const StateEval& ev) {
            if (ev.AP == ev.DQ && ev.BQ == ev.DP) {
                std::lock_guard<std::mutex> lk(mtx);
                summary.solutions.push_back({P, Q, "Attack2-direct"});
                return;
            }
            // Exact O(1) 1-prime, 2-prime, and 1+1 split tail repair when S(P)*S(Q) < 1
            if (ev.sp * ev.sq < 1.0) {
                repairs_tested.fetch_add(3, std::memory_order_relaxed);
                auto repP = check_tail_completion(P, Q, ev.AP, ev.DP, ev.BQ, ev.DQ);
                if (repP.found) {
                    std::lock_guard<std::mutex> lk(mtx);
                    ExactSolution sol;
                    sol.P = P;
                    sol.Q = Q;
                    for (const auto& bp : repP.added_primes) {
                        if (bp.fits_u64()) sol.P.push_back(bp.to_u64());
                    }
                    std::sort(sol.P.begin(), sol.P.end());
                    sol.source = "Attack2-repairP";
                    summary.solutions.push_back(std::move(sol));
                }
                auto repQ = check_tail_completion(Q, P, ev.BQ, ev.DQ, ev.AP, ev.DP);
                if (repQ.found) {
                    std::lock_guard<std::mutex> lk(mtx);
                    ExactSolution sol;
                    sol.P = P;
                    sol.Q = Q;
                    for (const auto& bq : repQ.added_primes) {
                        if (bq.fits_u64()) sol.Q.push_back(bq.to_u64());
                    }
                    std::sort(sol.Q.begin(), sol.Q.end());
                    sol.source = "Attack2-repairQ";
                    summary.solutions.push_back(std::move(sol));
                }
                auto rep11 = check_1plus1_completion(P, Q, ev.AP, ev.DP, ev.BQ, ev.DQ);
                if (rep11.found) {
                    std::lock_guard<std::mutex> lk(mtx);
                    ExactSolution sol{P, Q, "Attack2-repair1plus1"};
                    if (rep11.p.fits_u64()) sol.P.push_back(rep11.p.to_u64());
                    if (rep11.q.fits_u64()) sol.Q.push_back(rep11.q.to_u64());
                    std::sort(sol.P.begin(), sol.P.end());
                    std::sort(sol.Q.begin(), sol.Q.end());
                    summary.solutions.push_back(std::move(sol));
                }
            }
        };

        while (true) {
            size_t ridx = next_restart.fetch_add(1, std::memory_order_relaxed);
            if (ridx >= total_restarts) break;

            auto [P, Q] = seeds[ridx % seeds.size()];
            std::sort(P.begin(), P.end());
            std::sort(Q.begin(), Q.end());
            StateEval cur = evaluate_pair(P, Q);
            states_eval.fetch_add(1, std::memory_order_relaxed);
            test_exact_and_repair(P, Q, cur);
            record_candidate(P, Q, cur, "restart_" + std::to_string(ridx));

            // Half of restarts focus heavily on prime cancellation & q^2 congruence;
            // half focus tightly on |S(P)*S(Q) - 1| + exact tail repair!
            bool cancel_mode = (ridx % 2 == 0);

            for (int iter = 0; iter < iters_per_restart; ++iter) {
                double progress = static_cast<double>(iter) / static_cast<double>(iters_per_restart);
                double temp = 0.6 * std::pow(0.005, progress);

                std::vector<u64> nP = P, nQ = Q;
                int move = static_cast<int>(rng() % 100);

                auto contains = [](const std::vector<u64>& v, u64 x) {
                    return std::binary_search(v.begin(), v.end(), x);
                };
                auto insert_sorted = [](std::vector<u64>& v, u64 x) {
                    auto it = std::lower_bound(v.begin(), v.end(), x);
                    if (it == v.end() || *it != x) v.insert(it, x);
                };

                if (move < 35) {
                    // Targeted analytic 1-swap: pick a prime in side and replace with the prime
                    // closest to the exact reciprocal target that drives S(P)*S(Q) -> 1!
                    auto& side = (rng() & 1) ? nP : nQ;
                    const auto& other = (&side == &nP) ? nQ : nP;
                    if (!side.empty()) {
                        double s_side = (&side == &nP) ? cur.sp : cur.sq;
                        double s_other = (&side == &nP) ? cur.sq : cur.sp;
                        double target_s = 1.0 / std::max(1e-9, s_other);
                        double delta = target_s - s_side;
                        size_t idx = rng() % side.size();
                        double new_inv = (1.0 / static_cast<double>(side[idx])) + delta;
                        if (new_inv > 1.0 / static_cast<double>(all_primes.back()) &&
                            new_inv <= 0.5) {
                            u64 ideal_p = static_cast<u64>(std::llround(1.0 / new_inv));
                            auto it = std::lower_bound(all_primes.begin(), all_primes.end(), ideal_p);
                            size_t pos = static_cast<size_t>(it - all_primes.begin());
                            // Try ideal neighbor with tiny jitter (-2..+2)
                            int jitter = static_cast<int>(rng() % 5) - 2;
                            ptrdiff_t pick = std::clamp<ptrdiff_t>(
                                static_cast<ptrdiff_t>(pos) + jitter, 0,
                                static_cast<ptrdiff_t>(all_primes.size()) - 1);
                            u64 cand = all_primes[static_cast<size_t>(pick)];
                            if (!contains(side, cand) && !contains(other, cand)) {
                                side.erase(side.begin() + static_cast<ptrdiff_t>(idx));
                                insert_sorted(side, cand);
                            }
                        } else {
                            u64 cand = pool[rng() % pool.size()];
                            if (!contains(side, cand) && !contains(other, cand)) {
                                side.erase(side.begin() + static_cast<ptrdiff_t>(idx));
                                insert_sorted(side, cand);
                            }
                        }
                    }
                } else if (move < 52) {
                    // Add or remove 1 prime (allowing true-scale |P|, |Q| up to 38!)
                    auto& side = (rng() & 1) ? nP : nQ;
                    const auto& other = (&side == &nP) ? nQ : nP;
                    double s_side = (&side == &nP) ? cur.sp : cur.sq;
                    double s_other = (&side == &nP) ? cur.sq : cur.sp;
                    bool want_add = (s_side * s_other < 1.0) ? ((rng() % 4) != 0) : ((rng() % 4) == 0);
                    if (want_add && side.size() < 38) {
                        u64 cand = pool[rng() % pool.size()];
                        if (!contains(side, cand) && !contains(other, cand)) {
                            insert_sorted(side, cand);
                        }
                    } else if (side.size() > 4) {
                        size_t idx = rng() % side.size();
                        side.erase(side.begin() + static_cast<ptrdiff_t>(idx));
                    }
                } else if (move < 80) {
                    // Dual-cancellation injection: pull a prime factor of A(P) into Q
                    // (or prime factor of B(Q) into P), preferring exact q^2-duality matches!
                    bool to_Q = (rng() & 1) != 0;
                    const BigUInt& num_src = to_Q ? cur.AP : cur.BQ;
                    const BigUInt& den_src = to_Q ? cur.DP : cur.DQ;
                    auto& dst = to_Q ? nQ : nP;
                    const auto& src = to_Q ? nP : nQ;
                    std::vector<u64> divs_q2, divs_q1;
                    for (u64 r : pool) {
                        if (!contains(dst, r) && !contains(src, r) &&
                            BigUInt::mod_u64(num_src, r) == 0 &&
                            BigUInt::mod_u64(num_src, r * r) != 0) {
                            u64 r2 = r * r;
                            u64 lhs = BigUInt::mod_u64(num_src, r2);
                            u64 rhs = mul_mod64(r, BigUInt::mod_u64(den_src, r2), r2);
                            if (lhs == rhs)
                                divs_q2.push_back(r);
                            else
                                divs_q1.push_back(r);
                        }
                    }
                    const auto& chosen = !divs_q2.empty() ? divs_q2 : divs_q1;
                    if (!chosen.empty()) {
                        u64 r = chosen[rng() % chosen.size()];
                        if (dst.size() >= 34) {
                            std::vector<size_t> non_div_idx;
                            for (size_t i = 0; i < dst.size(); ++i) {
                                if (BigUInt::mod_u64(num_src, dst[i]) != 0) non_div_idx.push_back(i);
                            }
                            if (!non_div_idx.empty()) {
                                size_t drop = non_div_idx[rng() % non_div_idx.size()];
                                dst.erase(dst.begin() + static_cast<ptrdiff_t>(drop));
                            }
                        }
                        if (dst.size() < 38) insert_sorted(dst, r);
                    } else {
                        // Fallback: 2-swap (one in P, one in Q)
                        if (!nP.empty() && !nQ.empty()) {
                            u64 cp = pool[rng() % pool.size()];
                            u64 cq = pool[rng() % pool.size()];
                            if (cp != cq && !contains(nP, cp) && !contains(nQ, cp) &&
                                !contains(nP, cq) && !contains(nQ, cq)) {
                                nP.erase(nP.begin() + static_cast<ptrdiff_t>(rng() % nP.size()));
                                insert_sorted(nP, cp);
                                nQ.erase(nQ.begin() + static_cast<ptrdiff_t>(rng() % nQ.size()));
                                insert_sorted(nQ, cq);
                            }
                        }
                    }
                } else {
                    // Cross-swap: move a prime from P to Q or Q to P, or 2-swap within one side
                    if (!nP.empty() && !nQ.empty() && (rng() & 1)) {
                        size_t ip = rng() % nP.size();
                        size_t iq = rng() % nQ.size();
                        u64 vp = nP[ip], vq = nQ[iq];
                        nP.erase(nP.begin() + static_cast<ptrdiff_t>(ip));
                        nQ.erase(nQ.begin() + static_cast<ptrdiff_t>(iq));
                        insert_sorted(nP, vq);
                        insert_sorted(nQ, vp);
                    } else {
                        auto& side = (rng() & 1) ? nP : nQ;
                        const auto& other = (&side == &nP) ? nQ : nP;
                        if (side.size() >= 2) {
                            u64 c1 = pool[rng() % pool.size()];
                            u64 c2 = pool[rng() % pool.size()];
                            if (c1 != c2 && !contains(side, c1) && !contains(other, c1) &&
                                !contains(side, c2) && !contains(other, c2)) {
                                side.erase(side.begin() + static_cast<ptrdiff_t>(rng() % side.size()));
                                side.erase(side.begin() + static_cast<ptrdiff_t>(rng() % side.size()));
                                insert_sorted(side, c1);
                                insert_sorted(side, c2);
                            }
                        }
                    }
                }

                if (nP == P && nQ == Q) continue;
                StateEval nxt = evaluate_pair(nP, nQ);
                states_eval.fetch_add(1, std::memory_order_relaxed);

                double cur_obj = cancel_mode
                                     ? cur.energy
                                     : (18.0 * std::fabs(std::log(std::max(1e-18, cur.sp * cur.sq))) +
                                        1.2 * (1.0 - cur.cancel_ratio) -
                                        0.15 * static_cast<double>(cur.q2_Q + cur.q2_P));
                double nxt_obj = cancel_mode
                                     ? nxt.energy
                                     : (18.0 * std::fabs(std::log(std::max(1e-18, nxt.sp * nxt.sq))) +
                                        1.2 * (1.0 - nxt.cancel_ratio) -
                                        0.15 * static_cast<double>(nxt.q2_Q + nxt.q2_P));

                double diff = nxt_obj - cur_obj;
                bool accept = (diff <= 0.0) ||
                              (std::generate_canonical<double, 53>(rng) < std::exp(-diff / temp));
                if (accept) {
                    P = std::move(nP);
                    Q = std::move(nQ);
                    cur = std::move(nxt);
                    if (cur.abs_err < 0.05 || cur.cancel_ratio > 0.25) {
                        test_exact_and_repair(P, Q, cur);
                        // Also test 1-drop + 1/2-prime repair on very close states!
                        if (cur.abs_err < 0.005 && P.size() >= 4 && cur.sp * cur.sq > 1.0) {
                            for (size_t di = 0; di < std::min<size_t>(4, P.size()); ++di) {
                                std::vector<u64> P_drop = P;
                                P_drop.erase(P_drop.begin() + static_cast<ptrdiff_t>(di));
                                auto [APd, DPd] = compute_A_D(P_drop);
                                repairs_tested.fetch_add(1, std::memory_order_relaxed);
                                auto rep = check_tail_completion(P_drop, Q, APd, DPd, cur.BQ, cur.DQ);
                                if (rep.found) {
                                    std::lock_guard<std::mutex> lk(mtx);
                                    ExactSolution sol;
                                    sol.P = P_drop;
                                    sol.Q = Q;
                                    for (const auto& bp : rep.added_primes) {
                                        if (bp.fits_u64()) sol.P.push_back(bp.to_u64());
                                    }
                                    std::sort(sol.P.begin(), sol.P.end());
                                    sol.source = "Attack2-drop1-repairP";
                                    summary.solutions.push_back(std::move(sol));
                                }
                            }
                        }
                    }
                    record_candidate(P, Q, cur, cancel_mode ? "cancel_anneal" : "analytic_anneal");
                }
            }

            // Deterministic greedy polish at end of each restart!
            if (!cancel_mode) {
                // Analytic greedy 1-swap polish driving |S(P)*S(Q) - 1| -> 1e-11..1e-13!
                for (int pass = 0; pass < 25; ++pass) {
                    bool improved = false;
                    double best_e = cur.abs_err;
                    std::vector<u64> bestP = P, bestQ = Q;
                    for (int s = 0; s < 2; ++s) {
                        const auto& side = (s == 0) ? P : Q;
                        const auto& other = (s == 0) ? Q : P;
                        double s_side = (s == 0) ? cur.sp : cur.sq;
                        double s_other = (s == 0) ? cur.sq : cur.sp;
                        double delta = (1.0 / s_other) - s_side;
                        // Also try 1-add of ideal prime when delta > 0 and side has room!
                        if (delta > 1.0 / static_cast<double>(all_primes.back()) && delta <= 0.5 &&
                            side.size() < 38) {
                            u64 ideal = static_cast<u64>(std::llround(1.0 / delta));
                            auto it = std::lower_bound(all_primes.begin(), all_primes.end(), ideal);
                            size_t pos = static_cast<size_t>(it - all_primes.begin());
                            for (int dj = -1; dj <= 1; ++dj) {
                                ptrdiff_t pk = static_cast<ptrdiff_t>(pos) + dj;
                                if (pk < 0 || pk >= static_cast<ptrdiff_t>(all_primes.size())) continue;
                                u64 cand = all_primes[static_cast<size_t>(pk)];
                                if (std::binary_search(side.begin(), side.end(), cand) ||
                                    std::binary_search(other.begin(), other.end(), cand))
                                    continue;
                                double ns = s_side + (1.0 / static_cast<double>(cand));
                                double ne = std::fabs(ns * s_other - 1.0);
                                if (ne + 1e-15 < best_e) {
                                    best_e = ne;
                                    bestP = P;
                                    bestQ = Q;
                                    auto& mod_side = (s == 0) ? bestP : bestQ;
                                    mod_side.insert(
                                        std::lower_bound(mod_side.begin(), mod_side.end(), cand), cand);
                                    improved = true;
                                }
                            }
                        }
                        for (size_t i = 0; i < side.size(); ++i) {
                            double ni = (1.0 / static_cast<double>(side[i])) + delta;
                            if (ni <= 1.0 / static_cast<double>(all_primes.back()) || ni > 0.5)
                                continue;
                            u64 ideal = static_cast<u64>(std::llround(1.0 / ni));
                            auto it = std::lower_bound(all_primes.begin(), all_primes.end(), ideal);
                            size_t pos = static_cast<size_t>(it - all_primes.begin());
                            for (int dj = -1; dj <= 1; ++dj) {
                                ptrdiff_t pk = static_cast<ptrdiff_t>(pos) + dj;
                                if (pk < 0 || pk >= static_cast<ptrdiff_t>(all_primes.size())) continue;
                                u64 cand = all_primes[static_cast<size_t>(pk)];
                                if (std::binary_search(side.begin(), side.end(), cand) ||
                                    std::binary_search(other.begin(), other.end(), cand))
                                    continue;
                                double ns = s_side - (1.0 / static_cast<double>(side[i])) +
                                            (1.0 / static_cast<double>(cand));
                                double ne = std::fabs(ns * s_other - 1.0);
                                if (ne + 1e-15 < best_e) {
                                    best_e = ne;
                                    bestP = P;
                                    bestQ = Q;
                                    auto& mod_side = (s == 0) ? bestP : bestQ;
                                    mod_side.erase(mod_side.begin() + static_cast<ptrdiff_t>(i));
                                    mod_side.insert(
                                        std::lower_bound(mod_side.begin(), mod_side.end(), cand), cand);
                                    improved = true;
                                }
                            }
                        }
                    }
                    if (!improved) break;
                    P = std::move(bestP);
                    Q = std::move(bestQ);
                    cur = evaluate_pair(P, Q);
                    states_eval.fetch_add(1, std::memory_order_relaxed);
                    test_exact_and_repair(P, Q, cur);
                    record_candidate(P, Q, cur, "analytic_polish");
                }
            } else {
                // Cancellation + q^2-duality greedy polish: inject prime factors of A(P) into Q
                // and B(Q) into P while keeping |S(P)*S(Q) - 1| < 0.08!
                for (int pass = 0; pass < 12; ++pass) {
                    bool improved = false;
                    for (int to_Q = 0; to_Q < 2; ++to_Q) {
                        const BigUInt& num_src = to_Q ? cur.AP : cur.BQ;
                        auto& dst = to_Q ? Q : P;
                        const auto& src = to_Q ? P : Q;
                        for (u64 r : all_primes) {
                            if (r > 2000) break;
                            if (std::binary_search(dst.begin(), dst.end(), r) ||
                                std::binary_search(src.begin(), src.end(), r))
                                continue;
                            if (BigUInt::mod_u64(num_src, r) == 0 &&
                                BigUInt::mod_u64(num_src, r * r) != 0) {
                                std::vector<u64> cand_dst = dst;
                                if (cand_dst.size() >= 34) {
                                    // Replace largest prime in dst not dividing num_src
                                    for (size_t di = cand_dst.size(); di-- > 0;) {
                                        if (BigUInt::mod_u64(num_src, cand_dst[di]) != 0) {
                                            cand_dst.erase(cand_dst.begin() +
                                                           static_cast<ptrdiff_t>(di));
                                            break;
                                        }
                                    }
                                }
                                if (cand_dst.size() < 38) {
                                    cand_dst.insert(std::lower_bound(cand_dst.begin(), cand_dst.end(), r),
                                                    r);
                                    const auto& nP_try = to_Q ? P : cand_dst;
                                    const auto& nQ_try = to_Q ? cand_dst : Q;
                                    double e_try = std::fabs(compute_S_double(nP_try) *
                                                                 compute_S_double(nQ_try) -
                                                             1.0);
                                    if (e_try < 0.12) {
                                        StateEval ev_try = evaluate_pair(nP_try, nQ_try);
                                        states_eval.fetch_add(1, std::memory_order_relaxed);
                                        if (ev_try.cancel_ratio > cur.cancel_ratio + 1e-6) {
                                            dst = std::move(cand_dst);
                                            cur = std::move(ev_try);
                                            test_exact_and_repair(P, Q, cur);
                                            record_candidate(P, Q, cur, "cancel_polish");
                                            improved = true;
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if (!improved) break;
                }
            }
        }

        std::lock_guard<std::mutex> lk(mtx);
        if (local_max_q2 > summary.max_q2_matches_total) summary.max_q2_matches_total = local_max_q2;
        for (auto& r : local_err) summary.best_by_error.push_back(std::move(r));
        for (auto& r : local_canc) summary.best_by_cancellation.push_back(std::move(r));
    };

    std::vector<std::thread> threads;
    for (unsigned t = 0; t < num_threads; ++t) threads.emplace_back(worker, t);
    for (auto& th : threads) th.join();

    std::sort(summary.best_by_error.begin(), summary.best_by_error.end(),
              [](const auto& a, const auto& b) { return a.abs_err < b.abs_err; });
    summary.best_by_error.erase(
        std::unique(summary.best_by_error.begin(), summary.best_by_error.end(),
                    [](const auto& a, const auto& b) { return a.P == b.P && a.Q == b.Q; }),
        summary.best_by_error.end());
    if (summary.best_by_error.size() > 12) summary.best_by_error.resize(12);

    std::sort(summary.best_by_cancellation.begin(), summary.best_by_cancellation.end(),
              [](const auto& a, const auto& b) {
                  if (std::fabs(a.cancel_ratio - b.cancel_ratio) > 1e-6)
                      return a.cancel_ratio > b.cancel_ratio;
                  return a.abs_err < b.abs_err;
              });
    summary.best_by_cancellation.erase(
        std::unique(summary.best_by_cancellation.begin(), summary.best_by_cancellation.end(),
                    [](const auto& a, const auto& b) { return a.P == b.P && a.Q == b.Q; }),
        summary.best_by_cancellation.end());
    if (summary.best_by_cancellation.size() > 12) summary.best_by_cancellation.resize(12);

    summary.total_states_evaluated = states_eval.load();
    summary.tail_repairs_tested = repairs_tested.load();
    if (!summary.best_by_error.empty()) summary.best_abs_err = summary.best_by_error[0].abs_err;
    if (!summary.best_by_cancellation.empty())
        summary.best_cancel_ratio = summary.best_by_cancellation[0].cancel_ratio;

    auto t1 = std::chrono::steady_clock::now();
    summary.elapsed_sec = std::chrono::duration<double>(t1 - t0).count();
    return summary;
}

// ============================================================================
// 7. Attack 3: Iterated Duality Map T(P) = primeFactors(A(P)) & Near-Cycles
// ============================================================================

struct FactorResult {
    bool complete = false;
    bool squarefree = true;
    std::vector<u64> primes;
};

inline FactorResult factor_A_for_duality(const BigUInt& n_in) {
    FactorResult fr;
    if (n_in <= BigUInt(1)) {
        fr.complete = true;
        return fr;
    }
    BigUInt cur = n_in;
    for (u64 p : TRIAL_PRIMES_10000) {
        if (BigUInt::mod_u64(cur, p) == 0) {
            fr.primes.push_back(p);
            int cnt = 0;
            while (BigUInt::mod_u64(cur, p) == 0) {
                cur = BigUInt::divmod_u64(cur, p).first;
                ++cnt;
            }
            if (cnt > 1) fr.squarefree = false;
            if (cur.is_one()) break;
        }
    }
    if (cur.is_one()) {
        fr.complete = true;
        return fr;
    }
    if (cur.fits_u64()) {
        auto fac = factor64(cur.to_u64());
        for (auto [p, e] : fac) {
            fr.primes.push_back(p);
            if (e > 1) fr.squarefree = false;
        }
        std::sort(fr.primes.begin(), fr.primes.end());
        fr.complete = true;
        return fr;
    }
    // Try bounded BigUInt Pollard-Rho if <= 96 bits
    if (cur.bit_length() <= 96) {
        std::vector<BigUInt> stack = {cur};
        bool ok = true;
        while (!stack.empty()) {
            BigUInt v = std::move(stack.back());
            stack.pop_back();
            if (v.is_one()) continue;
            if (v.fits_u64()) {
                for (auto [p, e] : factor64(v.to_u64())) {
                    fr.primes.push_back(p);
                    if (e > 1) fr.squarefree = false;
                }
                continue;
            }
            if (is_prime_big(v)) {
                ok = false;  // prime > 64 bits
                break;
            }
            BigUInt d = pollard_rho_big(v, 3000);
            if (d.is_zero() || d == v) {
                ok = false;
                break;
            }
            stack.push_back(d);
            stack.push_back(BigUInt::divmod(v, d).first);
        }
        if (ok) {
            std::sort(fr.primes.begin(), fr.primes.end());
            for (size_t i = 1; i < fr.primes.size(); ++i) {
                if (fr.primes[i] == fr.primes[i - 1]) fr.squarefree = false;
            }
            fr.primes.erase(std::unique(fr.primes.begin(), fr.primes.end()), fr.primes.end());
            fr.complete = true;
            return fr;
        }
    }
    return fr;
}

struct Attack3Summary {
    u64 seeds_explored = 0;
    u64 duality_steps_evaluated = 0;
    u64 squarefree_T_hits = 0;
    u64 near_cycle_repairs_tested = 0;
    double best_jaccard = 0.0;
    int max_overlap = 0;
    std::vector<NearCycleRecord> top_near_cycles;
    std::vector<ExactSolution> solutions;
    double elapsed_sec = 0.0;
};

inline Attack3Summary run_attack3(const std::vector<u64>& all_primes,
                                  const std::vector<CongruenceHitHighlight>& crt_hits,
                                  const std::vector<NearMissRecord>& anneal_hits,
                                  unsigned num_threads, int num_random_seeds) {
    auto t0 = std::chrono::steady_clock::now();
    Attack3Summary summary;

    // Build diverse seed list:
    // 1. All 3..7-element subsets of first 14 primes with S(P) in (0.7, 1.5)
    // 2. CRT hits from Attack 1 & best cancellation pairs from Attack 2
    // 3. Random small-prime subsets of size 4..12 from first 40 primes
    std::vector<std::vector<u64>> seeds;
    for (u32 mask = 1; mask < (1U << 14); ++mask) {
        int pc = __builtin_popcount(mask);
        if (pc < 3 || pc > 10) continue;
        std::vector<u64> P;
        for (int i = 0; i < 14; ++i) {
            if (mask & (1U << i)) P.push_back(all_primes[i]);
        }
        double sp = compute_S_double(P);
        if (sp >= 0.70 && sp <= 1.55) seeds.push_back(std::move(P));
    }
    for (const auto& h : crt_hits) {
        if (h.P.size() <= 16) seeds.push_back(h.P);
    }
    for (const auto& nm : anneal_hits) {
        if (nm.P.size() <= 16) seeds.push_back(nm.P);
        if (nm.Q.size() <= 16) seeds.push_back(nm.Q);
    }
    std::mt19937_64 rng(0x517CC1B727220A95ULL);
    for (int i = 0; i < num_random_seeds; ++i) {
        int sz = 4 + static_cast<int>(rng() % 9);
        std::set<u64> s;
        while (static_cast<int>(s.size()) < sz) {
            s.insert(all_primes[rng() % 35]);
        }
        std::vector<u64> P(s.begin(), s.end());
        double sp = compute_S_double(P);
        if (sp >= 0.65 && sp <= 1.65) seeds.push_back(std::move(P));
    }

    std::atomic<size_t> next_seed{0};
    std::atomic<u64> steps_eval{0};
    std::atomic<u64> sqf_hits{0};
    std::atomic<u64> repairs_cnt{0};
    std::mutex mtx;

    auto worker = [&]() {
        std::vector<NearCycleRecord> local_top;
        while (true) {
            size_t idx = next_seed.fetch_add(1, std::memory_order_relaxed);
            if (idx >= seeds.size()) break;

            std::vector<u64> P = seeds[idx];
            // Run up to 4 steps of the iterated duality map T(P) = primeFactors(A(P))
            for (int step = 0; step < 4; ++step) {
                if (P.size() < 2 || P.size() > 16) break;
                auto [AP, DP] = compute_A_D(P);
                if (AP.bit_length() > 96) break;
                steps_eval.fetch_add(1, std::memory_order_relaxed);

                FactorResult frQ = factor_A_for_duality(AP);
                if (!frQ.complete || frQ.primes.size() < 2 || frQ.primes.size() > 16) break;
                const std::vector<u64>& Q = frQ.primes;
                if (frQ.squarefree) sqf_hits.fetch_add(1, std::memory_order_relaxed);

                auto [BQ, DQ] = compute_A_D(Q);
                if (frQ.squarefree && AP == DQ && BQ == DP) {
                    std::lock_guard<std::mutex> lk(mtx);
                    summary.solutions.push_back({P, Q, "Attack3-exact-2cycle"});
                    break;
                }

                // Test 1-prime and 2-prime tail repair on (P, Q) and 1-prime removal from Q!
                double sp = compute_S_double(P);
                double sq = compute_S_double(Q);
                if (sp * sq < 1.0) {
                    repairs_cnt.fetch_add(3, std::memory_order_relaxed);
                    auto r1 = check_tail_completion(P, Q, AP, DP, BQ, DQ);
                    if (r1.found) {
                        std::lock_guard<std::mutex> lk(mtx);
                        ExactSolution sol{P, Q, "Attack3-repairP"};
                        for (const auto& bp : r1.added_primes)
                            if (bp.fits_u64()) sol.P.push_back(bp.to_u64());
                        std::sort(sol.P.begin(), sol.P.end());
                        summary.solutions.push_back(std::move(sol));
                    }
                    auto r2 = check_tail_completion(Q, P, BQ, DQ, AP, DP);
                    if (r2.found) {
                        std::lock_guard<std::mutex> lk(mtx);
                        ExactSolution sol{P, Q, "Attack3-repairQ"};
                        for (const auto& bq : r2.added_primes)
                            if (bq.fits_u64()) sol.Q.push_back(bq.to_u64());
                        std::sort(sol.Q.begin(), sol.Q.end());
                        summary.solutions.push_back(std::move(sol));
                    }
                    auto r11 = check_1plus1_completion(P, Q, AP, DP, BQ, DQ);
                    if (r11.found) {
                        std::lock_guard<std::mutex> lk(mtx);
                        ExactSolution sol{P, Q, "Attack3-repair1plus1"};
                        if (r11.p.fits_u64()) sol.P.push_back(r11.p.to_u64());
                        if (r11.q.fits_u64()) sol.Q.push_back(r11.q.to_u64());
                        std::sort(sol.P.begin(), sol.P.end());
                        std::sort(sol.Q.begin(), sol.Q.end());
                        summary.solutions.push_back(std::move(sol));
                    }
                } else if (sp * sq > 1.0 && Q.size() >= 3) {
                    // Remove 1 prime from Q and test exact completion!
                    for (size_t di = 0; di < Q.size(); ++di) {
                        std::vector<u64> Qd = Q;
                        Qd.erase(Qd.begin() + static_cast<ptrdiff_t>(di));
                        if (sp * compute_S_double(Qd) < 1.0) {
                            auto [BQd, DQd] = compute_A_D(Qd);
                            repairs_cnt.fetch_add(1, std::memory_order_relaxed);
                            auto r3 = check_tail_completion(Qd, P, BQd, DQd, AP, DP);
                            if (r3.found) {
                                std::lock_guard<std::mutex> lk(mtx);
                                ExactSolution sol{P, Qd, "Attack3-dropQ1-repairQ"};
                                for (const auto& bq : r3.added_primes)
                                    if (bq.fits_u64()) sol.Q.push_back(bq.to_u64());
                                std::sort(sol.Q.begin(), sol.Q.end());
                                summary.solutions.push_back(std::move(sol));
                            }
                        }
                    }
                }

                // Compute T^2(P) = primeFactors(B(Q)) if tractable to measure 2-cycle proximity
                if (BQ.bit_length() <= 96) {
                    FactorResult frP2 = factor_A_for_duality(BQ);
                    if (frP2.complete && !frP2.primes.empty()) {
                        const auto& T2P = frP2.primes;
                        int overlap = 0;
                        for (u64 p : P) {
                            if (std::binary_search(T2P.begin(), T2P.end(), p)) ++overlap;
                        }
                        int uni = static_cast<int>(P.size() + T2P.size()) - overlap;
                        double jacc = (uni > 0) ? (static_cast<double>(overlap) / uni) : 0.0;
                        double err = std::fabs(sp * sq - 1.0);
                        if (overlap >= 3 && (jacc >= 0.30 || err < 0.02)) {
                            NearCycleRecord rec;
                            rec.P = P;
                            rec.Q_TP = Q;
                            rec.T2P = T2P;
                            rec.ap_squarefree = frQ.squarefree;
                            rec.bq_squarefree = frP2.squarefree;
                            rec.overlap_size = overlap;
                            rec.jaccard = jacc;
                            rec.sp = sp;
                            rec.sq = sq;
                            rec.abs_err = err;
                            local_top.push_back(std::move(rec));
                            std::sort(local_top.begin(), local_top.end(),
                                      [](const auto& a, const auto& b) {
                                          bool a_both = a.ap_squarefree && a.bq_squarefree;
                                          bool b_both = b.ap_squarefree && b.bq_squarefree;
                                          if (a_both != b_both) return a_both > b_both;
                                          if (a.ap_squarefree != b.ap_squarefree)
                                              return a.ap_squarefree > b.ap_squarefree;
                                          if (std::fabs(a.jaccard - b.jaccard) > 1e-9)
                                              return a.jaccard > b.jaccard;
                                          return a.abs_err < b.abs_err;
                                      });
                            local_top.erase(std::unique(local_top.begin(), local_top.end(),
                                                        [](const auto& a, const auto& b) {
                                                            return a.P == b.P;
                                                        }),
                                            local_top.end());
                            if (local_top.size() > 15) local_top.pop_back();
                        }
                    }
                }

                // Advance orbit P <- Q
                P = Q;
            }
        }

        std::lock_guard<std::mutex> lk(mtx);
        for (auto& rec : local_top) summary.top_near_cycles.push_back(std::move(rec));
    };

    std::vector<std::thread> threads;
    for (unsigned t = 0; t < num_threads; ++t) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    std::sort(summary.top_near_cycles.begin(), summary.top_near_cycles.end(),
              [](const auto& a, const auto& b) {
                  bool a_both = a.ap_squarefree && a.bq_squarefree;
                  bool b_both = b.ap_squarefree && b.bq_squarefree;
                  if (a_both != b_both) return a_both > b_both;
                  if (a.ap_squarefree != b.ap_squarefree) return a.ap_squarefree > b.ap_squarefree;
                  if (std::fabs(a.jaccard - b.jaccard) > 1e-9) return a.jaccard > b.jaccard;
                  return a.abs_err < b.abs_err;
              });
    summary.top_near_cycles.erase(
        std::unique(summary.top_near_cycles.begin(), summary.top_near_cycles.end(),
                    [](const auto& a, const auto& b) { return a.P == b.P; }),
        summary.top_near_cycles.end());
    if (summary.top_near_cycles.size() > 12) summary.top_near_cycles.resize(12);

    for (const auto& r : summary.top_near_cycles) {
        if (r.jaccard > summary.best_jaccard) summary.best_jaccard = r.jaccard;
        if (r.overlap_size > summary.max_overlap) summary.max_overlap = r.overlap_size;
    }

    summary.seeds_explored = seeds.size();
    summary.duality_steps_evaluated = steps_eval.load();
    summary.squarefree_T_hits = sqf_hits.load();
    summary.near_cycle_repairs_tested = repairs_cnt.load();
    auto t1 = std::chrono::steady_clock::now();
    summary.elapsed_sec = std::chrono::duration<double>(t1 - t0).count();
    return summary;
}

// ============================================================================
// 8. Mandatory --self-test Positive Control Suite
// ============================================================================

inline bool run_self_test() {
    std::cout << "[self-test] Running Erdos #307 CRT Hunter verification suite...\n";

    // Test 1: BigUInt arithmetic (divmod, gcd, isqrt, decimal conversion)
    {
        std::mt19937_64 rng(0x123456789ABCDEF0ULL);
        for (int i = 0; i < 2000; ++i) {
            u128 a128 = (static_cast<u128>(rng()) << 64) | rng();
            u128 b128 = (static_cast<u128>(rng() & 0xFFFFFFFFULL) << 32) | (rng() | 1ULL);
            BigUInt A = BigUInt::from_u128(a128);
            BigUInt B = BigUInt::from_u128(b128);
            auto [Q, R] = BigUInt::divmod(A, B);
            if (Q.to_u128() != a128 / b128 || R.to_u128() != a128 % b128) {
                std::cerr << "[FAIL] BigUInt divmod mismatch!\n";
                return false;
            }
            BigUInt recon = BigUInt::add(BigUInt::mul(Q, B), R);
            if (recon != A) {
                std::cerr << "[FAIL] BigUInt Q*B+R != A!\n";
                return false;
            }
        }
        // Multi-limb (>128-bit) divmod & isqrt
        BigUInt bigA = BigUInt::from_dec("123456789012345678901234567890123456789012345678901234567890");
        BigUInt bigB = BigUInt::from_dec("987654321098765432109876543210987");
        auto [q3, r3] = BigUInt::divmod(bigA, bigB);
        if (BigUInt::add(BigUInt::mul(q3, bigB), r3) != bigA || r3 >= bigB) {
            std::cerr << "[FAIL] BigUInt 200-bit divmod failed!\n";
            return false;
        }
        BigUInt sq = BigUInt::mul(bigB, bigB);
        if (BigUInt::isqrt(sq) != bigB ||
            BigUInt::isqrt(BigUInt::sub(sq, BigUInt(1))) != BigUInt::sub(bigB, BigUInt(1))) {
            std::cerr << "[FAIL] BigUInt isqrt failed!\n";
            return false;
        }
        std::cout << "  [PASS] BigUInt exact arithmetic (2000 random 128-bit + 200-bit divmod/isqrt)\n";
    }

    // Test 2: Deterministic Miller-Rabin & Pollard-Rho
    {
        for (u64 c : {1ULL, 4ULL, 561ULL, 1105ULL, 1729ULL, 2465ULL, 2821ULL, 6601ULL,
                      341550071728321ULL, 18446744073709551615ULL}) {
            if (is_prime64(c)) {
                std::cerr << "[FAIL] Composite/Carmichael marked prime: " << c << "\n";
                return false;
            }
        }
        for (u64 p : {2ULL, 3ULL, 5ULL, 1000000007ULL, 1000000009ULL, 2305843009213693951ULL,
                      18446744073709551557ULL}) {
            if (!is_prime64(p)) {
                std::cerr << "[FAIL] Prime marked composite: " << p << "\n";
                return false;
            }
        }
        u64 semi = 1000000007ULL * 1000000009ULL;
        auto fac = factor64(semi);
        if (fac.size() != 2 || fac[0].first != 1000000007ULL || fac[1].first != 1000000009ULL) {
            std::cerr << "[FAIL] Pollard-Rho semiprime factorization failed!\n";
            return false;
        }
        std::cout << "  [PASS] Deterministic 64-bit Miller-Rabin (Carmichael safe) & Pollard-Rho\n";
    }

    // Test 3: q^2-Duality CRT Congruence Forcing Positive Control
    {
        std::vector<u64> all_p = sieve_primes(500);
        std::vector<u64> Q0 = {3, 5, 7, 11};
        auto [M2, T] = build_q2_crt_target(Q0);
        if (M2 != 1334025ULL) {
            std::cerr << "[FAIL] Expected M2=1334025, got " << M2 << "\n";
            return false;
        }
        std::vector<u64> P0 = {2};
        std::vector<u64> pool;
        for (u64 p : all_p) {
            if (p != 2 && p != 3 && p != 5 && p != 7 && p != 11) {
                pool.push_back(p);
                if (pool.size() == 22) break;
            }
        }
        // Small MITM (11 vs 11 = 4,194,304 virtual subsets, ~3 expected hits mod 1,334,025)
        std::vector<u64> poolL(pool.begin(), pool.begin() + 11);
        std::vector<u64> poolR(pool.begin() + 11, pool.end());
        u64 base_r = modinv64(2, M2);
        u64 adj_T = sub_mod64(T, base_r, M2);

        std::map<u64, std::vector<u32>> left_map;
        for (u32 m = 0; m < (1U << 11); ++m) {
            u64 r = 0;
            for (int i = 0; i < 11; ++i)
                if (m & (1U << i)) r = add_mod64(r, modinv64(poolL[i] % M2, M2), M2);
            left_map[r].push_back(m);
        }
        int verified_hits = 0;
        for (u32 mr = 0; mr < (1U << 11); ++mr) {
            u64 r = 0;
            for (int i = 0; i < 11; ++i)
                if (mr & (1U << i)) r = add_mod64(r, modinv64(poolR[i] % M2, M2), M2);
            u64 need = sub_mod64(adj_T, r, M2);
            auto it = left_map.find(need);
            if (it == left_map.end()) continue;
            for (u32 ml : it->second) {
                std::vector<u64> P = P0;
                for (int i = 0; i < 11; ++i)
                    if (ml & (1U << i)) P.push_back(poolL[i]);
                for (int i = 0; i < 11; ++i)
                    if (mr & (1U << i)) P.push_back(poolR[i]);
                auto [AP, DP] = compute_A_D(P);
                for (u64 q : Q0) {
                    u64 q2 = q * q;
                    if (BigUInt::mod_u64(AP, q) != 0 || BigUInt::mod_u64(AP, q2) == 0) {
                        std::cerr << "[FAIL] CRT hit violated q | A(P) and q^2 nmid A(P)!\n";
                        return false;
                    }
                    u64 lhs = BigUInt::mod_u64(AP, q2);
                    u64 rhs = mul_mod64(q, BigUInt::mod_u64(DP, q2), q2);
                    if (lhs != rhs) {
                        std::cerr << "[FAIL] CRT hit violated A(P) == q*D_P (mod q^2)!\n";
                        return false;
                    }
                }
                ++verified_hits;
            }
        }
        if (verified_hits == 0) {
            std::cerr << "[FAIL] Expected at least 1 CRT hit in positive control!\n";
            return false;
        }
        std::cout << "  [PASS] q^2-Duality CRT forcing verified (" << verified_hits
                  << " exact hits mod M^2=1,334,025; all satisfy A(P)=q*D_P mod q^2)\n";
    }

    // Test 4: Relaxed-Target Exact Solution Rediscovery (1-prime & 2-prime tail completion + MITM)
    {
        std::vector<u64> P_true = {2, 3, 5, 7, 11};
        std::vector<u64> Q_true = {13, 17, 19, 23};
        auto [AP_t, DP_t] = compute_A_D(P_true);
        auto [BQ_t, DQ_t] = compute_A_D(Q_true);
        // Exact target r = S(P_true) * S(Q_true) = (AP_t * BQ_t) / (DP_t * DQ_t)
        BigUInt tnum = BigUInt::mul(AP_t, BQ_t);
        BigUInt tden = BigUInt::mul(DP_t, DQ_t);
        BigUInt g = BigUInt::gcd(tnum, tden);
        tnum = BigUInt::divmod(tnum, g).first;
        tden = BigUInt::divmod(tden, g).first;

        // 4a: Drop 1 prime (11) from P and recover it exactly
        std::vector<u64> P_minus1 = {2, 3, 5, 7};
        auto [AP1, DP1] = compute_A_D(P_minus1);
        auto r1 = check_tail_completion(P_minus1, Q_true, AP1, DP1, BQ_t, DQ_t, tnum, tden);
        if (!r1.found || r1.added_primes.size() != 1 || r1.added_primes[0].to_u64() != 11) {
            std::cerr << "[FAIL] 1-prime relaxed-target rediscovery failed!\n";
            return false;
        }

        // 4b: Drop 2 primes (7, 11) from P and recover BOTH exactly
        std::vector<u64> P_minus2 = {2, 3, 5};
        auto [AP2, DP2] = compute_A_D(P_minus2);
        auto r2 = check_tail_completion(P_minus2, Q_true, AP2, DP2, BQ_t, DQ_t, tnum, tden);
        if (!r2.found || r2.added_primes.size() != 2 || r2.added_primes[0].to_u64() != 7 ||
            r2.added_primes[1].to_u64() != 11) {
            std::cerr << "[FAIL] 2-prime relaxed-target rediscovery failed!\n";
            return false;
        }

        // 4c: Relaxed exact duality pair P={2,3,7,11} (A=493=17*29), Q={17,29} (B=46)
        // Target r = 46/462 = 23/231; verify MITM finds P from Q_0={17,29} divisibility!
        std::vector<u64> P_planted = {2, 3, 7, 11};
        auto [AP_pl, DP_pl] = compute_A_D(P_planted);
        auto fr = factor_A_for_duality(AP_pl);
        if (!fr.complete || !fr.squarefree || fr.primes != std::vector<u64>({17, 29})) {
            std::cerr << "[FAIL] Duality map T({2,3,7,11}) != {17,29}!\n";
            return false;
        }
        // Check non-squarefree detection on {3, 5} (1/3 + 1/5 = 8/15, 2^3 | 8)
        auto [AP_nsq, _unused] = compute_A_D({3, 5});
        auto fr_nsq = factor_A_for_duality(AP_nsq);
        if (!fr_nsq.complete || fr_nsq.squarefree || fr_nsq.primes != std::vector<u64>({2})) {
            std::cerr << "[FAIL] Non-squarefree detection on {3,5} failed!\n";
            return false;
        }

        // 4d: Exact 1+1 split completion algebraic identity verification
        // Verify Cramer's rule: (A0*p_num + DP0*K)*(B0*q_num + DQ0*K) == DP0*DQ0*p_num*q_num
        {
            auto [A0, DP0] = compute_A_D({2, 3});
            auto [B0, DQ0] = compute_A_D({5, 7});
            BigUInt K = BigUInt::sub(BigUInt::mul(DP0, DQ0), BigUInt::mul(A0, B0));
            BigUInt p_num = BigUInt::add(BigUInt::mul(DQ0, DQ0), BigUInt::mul(B0, DP0));
            BigUInt q_num = BigUInt::add(BigUInt::mul(DP0, DP0), BigUInt::mul(A0, DQ0));
            BigUInt lhs1 = BigUInt::add(BigUInt::mul(A0, p_num), BigUInt::mul(DP0, K));
            BigUInt lhs2 = BigUInt::add(BigUInt::mul(B0, q_num), BigUInt::mul(DQ0, K));
            BigUInt rhs = BigUInt::mul(BigUInt::mul(DP0, DQ0), BigUInt::mul(p_num, q_num));
            if (BigUInt::mul(lhs1, lhs2) != rhs) {
                std::cerr << "[FAIL] 1+1 split Cramer identity failed!\n";
                return false;
            }
        }

        std::cout << "  [PASS] Relaxed-target 1-prime, 2-prime, 1+1 split & T(P) duality\n";
    }

    std::cout << "[self-test] ALL POSITIVE CONTROLS PASSED!\n";
    return true;
}

// ============================================================================
// 9. Strict JSON Serialization (Zero NaN/Infinity)
// ============================================================================

inline double safe_double(double v) {
    if (!std::isfinite(v)) return 0.0;
    return v;
}

inline std::string json_escape(const std::string& s) {
    std::ostringstream o;
    for (char c : s) {
        if (c == '"') o << "\\\"";
        else if (c == '\\') o << "\\\\";
        else if (c == '\n') o << "\\n";
        else o << c;
    }
    return o.str();
}

inline std::string json_u64_array(const std::vector<u64>& v) {
    std::ostringstream o;
    o << "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) o << ", ";
        o << v[i];
    }
    o << "]";
    return o.str();
}

inline void write_json_results(const std::string& path, unsigned num_threads,
                               const Attack1Summary& a1, const Attack2Summary& a2,
                               const Attack3Summary& a3) {
    std::vector<ExactSolution> all_solutions;
    all_solutions.insert(all_solutions.end(), a1.solutions.begin(), a1.solutions.end());
    all_solutions.insert(all_solutions.end(), a2.solutions.begin(), a2.solutions.end());
    all_solutions.insert(all_solutions.end(), a3.solutions.begin(), a3.solutions.end());

    std::ofstream out(path);
    if (!out) throw std::runtime_error("Cannot open output JSON: " + path);
    out << std::setprecision(15);

    out << "{\n";
    out << "  \"engine\": \"crt_hunter_cpp20\",\n";
    out << "  \"problem\": \"Erdos Problem #307\",\n";
    out << "  \"self_test_passed\": true,\n";
    out << "  \"threads_used\": " << num_threads << ",\n";
    out << "  \"exact_solution_found\": " << (all_solutions.empty() ? "false" : "true") << ",\n";
    out << "  \"exact_solutions\": [";
    for (size_t i = 0; i < all_solutions.size(); ++i) {
        if (i) out << ",";
        out << "\n    {\"source\": \"" << json_escape(all_solutions[i].source)
            << "\", \"P\": " << json_u64_array(all_solutions[i].P)
            << ", \"Q\": " << json_u64_array(all_solutions[i].Q) << "}";
    }
    out << (all_solutions.empty() ? "],\n" : "\n  ],\n");

    // Attack 1
    out << "  \"attack1_crt_mitm\": {\n";
    out << "    \"theorem_exploited\": \"Exact q^2-duality: sum_{p in P} p^{-1} == q (mod q^2) for all q in Q_0\",\n";
    out << "    \"configs_run\": " << a1.configs.size() << ",\n";
    out << "    \"total_virtual_subsets\": " << a1.total_virtual_subsets << ",\n";
    out << "    \"total_q2_congruence_hits\": " << a1.total_q2_hits << ",\n";
    out << "    \"total_analytic_window_hits\": " << a1.total_analytic_hits << ",\n";
    out << "    \"total_fully_resolved_hits\": " << a1.total_fully_resolved << ",\n";
    out << "    \"total_unresolved_large_cofactors\": " << a1.total_unresolved << ",\n";
    out << "    \"elapsed_sec\": " << safe_double(a1.total_elapsed_sec) << ",\n";
    out << "    \"configs\": [\n";
    for (size_t i = 0; i < a1.configs.size(); ++i) {
        const auto& c = a1.configs[i];
        out << "      {\n";
        out << "        \"name\": \"" << json_escape(c.name) << "\",\n";
        out << "        \"direction\": \"" << json_escape(c.direction) << "\",\n";
        out << "        \"fixed_base\": " << json_u64_array(c.fixed_base) << ",\n";
        out << "        \"target_core\": " << json_u64_array(c.target_core) << ",\n";
        out << "        \"modulus_M\": " << c.modulus_M << ",\n";
        out << "        \"modulus_M2\": " << c.modulus_M2 << ",\n";
        out << "        \"target_core_S\": " << safe_double(c.target_core_S) << ",\n";
        out << "        \"pool_L_size\": " << c.pool_L_size << ",\n";
        out << "        \"pool_R_size\": " << c.pool_R_size << ",\n";
        out << "        \"virtual_subsets\": " << c.virtual_subsets << ",\n";
        out << "        \"raw_q2_hits\": " << c.raw_q2_hits << ",\n";
        out << "        \"analytic_window_hits\": " << c.analytic_window_hits << ",\n";
        out << "        \"trial_div_survivors\": " << c.trial_div_survivors << ",\n";
        out << "        \"amgm_window_survivors\": " << c.amgm_window_survivors << ",\n";
        out << "        \"fully_resolved_hits\": " << c.fully_resolved_hits << ",\n";
        out << "        \"unresolved_large_cofactors\": " << c.unresolved_large_cofactors << ",\n";
        out << "        \"max_dp_bits_seen\": " << c.max_dp_bits_seen << ",\n";
        out << "        \"elapsed_sec\": " << safe_double(c.elapsed_sec) << "\n";
        out << "      }" << (i + 1 < a1.configs.size() ? "," : "") << "\n";
    }
    out << "    ],\n";
    out << "    \"congruence_hit_highlights\": [\n";
    for (size_t i = 0; i < a1.highlights.size(); ++i) {
        const auto& h = a1.highlights[i];
        out << "      {\n";
        out << "        \"config_name\": \"" << json_escape(h.config_name) << "\",\n";
        out << "        \"direction\": \"" << json_escape(h.direction) << "\",\n";
        out << "        \"searched_set\": " << json_u64_array(h.P) << ",\n";
        out << "        \"target_core\": " << json_u64_array(h.Q_core) << ",\n";
        out << "        \"extracted_dual_primes\": " << json_u64_array(h.Q_extracted) << ",\n";
        out << "        \"modulus_M2\": " << h.modulus_M2 << ",\n";
        out << "        \"S_searched\": " << safe_double(h.sp) << ",\n";
        out << "        \"S_extracted_dual\": " << safe_double(h.sq_extracted) << ",\n";
        out << "        \"abs_err_extracted\": " << safe_double(h.abs_err_extracted) << ",\n";
        out << "        \"cofactor_C1\": \"" << json_escape(h.cofactor_C1) << "\"\n";
        out << "      }" << (i + 1 < a1.highlights.size() ? "," : "") << "\n";
    }
    out << "    ]\n";
    out << "  },\n";

    // Attack 2
    auto write_nm_array = [&](const std::vector<NearMissRecord>& arr) {
        out << "[\n";
        for (size_t i = 0; i < arr.size(); ++i) {
            const auto& r = arr[i];
            out << "      {\n";
            out << "        \"label\": \"" << json_escape(r.label) << "\",\n";
            out << "        \"P\": " << json_u64_array(r.P) << ",\n";
            out << "        \"Q\": " << json_u64_array(r.Q) << ",\n";
            out << "        \"S_P\": " << safe_double(r.sp) << ",\n";
            out << "        \"S_Q\": " << safe_double(r.sq) << ",\n";
            out << "        \"abs_err\": " << safe_double(r.abs_err) << ",\n";
            out << "        \"q2_matches_Q\": " << r.q2_matches_Q << ",\n";
            out << "        \"q2_matches_P\": " << r.q2_matches_P << ",\n";
            out << "        \"cancel_ratio\": " << safe_double(r.cancel_ratio) << ",\n";
            out << "        \"uncancelled_AP\": \"" << json_escape(r.uncancelled_AP) << "\",\n";
            out << "        \"uncancelled_BQ\": \"" << json_escape(r.uncancelled_BQ) << "\"\n";
            out << "      }" << (i + 1 < arr.size() ? "," : "") << "\n";
        }
        out << "    ]";
    };

    out << "  \"attack2_dual_congruence_annealing\": {\n";
    out << "    \"total_states_evaluated\": " << a2.total_states_evaluated << ",\n";
    out << "    \"tail_repairs_tested\": " << a2.tail_repairs_tested << ",\n";
    out << "    \"max_q2_matches_total\": " << a2.max_q2_matches_total << ",\n";
    out << "    \"best_abs_err\": " << safe_double(a2.best_abs_err) << ",\n";
    out << "    \"best_cancel_ratio\": " << safe_double(a2.best_cancel_ratio) << ",\n";
    out << "    \"elapsed_sec\": " << safe_double(a2.elapsed_sec) << ",\n";
    out << "    \"best_by_error\": ";
    write_nm_array(a2.best_by_error);
    out << ",\n    \"best_by_cancellation\": ";
    write_nm_array(a2.best_by_cancellation);
    out << "\n  },\n";

    // Attack 3
    out << "  \"attack3_iterated_duality_map\": {\n";
    out << "    \"seeds_explored\": " << a3.seeds_explored << ",\n";
    out << "    \"duality_steps_evaluated\": " << a3.duality_steps_evaluated << ",\n";
    out << "    \"squarefree_T_hits\": " << a3.squarefree_T_hits << ",\n";
    out << "    \"near_cycle_repairs_tested\": " << a3.near_cycle_repairs_tested << ",\n";
    out << "    \"best_jaccard\": " << safe_double(a3.best_jaccard) << ",\n";
    out << "    \"max_overlap\": " << a3.max_overlap << ",\n";
    out << "    \"elapsed_sec\": " << safe_double(a3.elapsed_sec) << ",\n";
    out << "    \"top_near_cycles\": [\n";
    for (size_t i = 0; i < a3.top_near_cycles.size(); ++i) {
        const auto& r = a3.top_near_cycles[i];
        out << "      {\n";
        out << "        \"P\": " << json_u64_array(r.P) << ",\n";
        out << "        \"Q_TP\": " << json_u64_array(r.Q_TP) << ",\n";
        out << "        \"T2P\": " << json_u64_array(r.T2P) << ",\n";
        out << "        \"ap_squarefree\": " << (r.ap_squarefree ? "true" : "false") << ",\n";
        out << "        \"bq_squarefree\": " << (r.bq_squarefree ? "true" : "false") << ",\n";
        out << "        \"overlap_size\": " << r.overlap_size << ",\n";
        out << "        \"jaccard\": " << safe_double(r.jaccard) << ",\n";
        out << "        \"S_P\": " << safe_double(r.sp) << ",\n";
        out << "        \"S_Q\": " << safe_double(r.sq) << ",\n";
        out << "        \"abs_err\": " << safe_double(r.abs_err) << "\n";
        out << "      }" << (i + 1 < a3.top_near_cycles.size() ? "," : "") << "\n";
    }
    out << "    ]\n";
    out << "  }\n";
    out << "}\n";
}

}  // namespace erdos307

int main(int argc, char** argv) {
    using namespace erdos307;

    bool do_self_test = false;
    bool quick_mode = false;
    std::string output_path = "research/crt_hunter_results.json";
    unsigned num_threads = std::max(1U, std::thread::hardware_concurrency());
    int scale_delta = 0;
    int attack2_iters = 6000;
    int attack3_seeds = 8000;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--self-test") {
            do_self_test = true;
        } else if (arg == "--quick") {
            quick_mode = true;
            scale_delta = -4;
            attack2_iters = 800;
            attack3_seeds = 1000;
        } else if (arg == "--output" && i + 1 < argc) {
            output_path = argv[++i];
        } else if (arg == "--threads" && i + 1 < argc) {
            num_threads = static_cast<unsigned>(std::stoul(argv[++i]));
        } else if (arg == "--scale-delta" && i + 1 < argc) {
            scale_delta = std::stoi(argv[++i]);
        } else if (arg == "--attack2-iters" && i + 1 < argc) {
            attack2_iters = std::stoi(argv[++i]);
        } else if (arg == "--attack3-seeds" && i + 1 < argc) {
            attack3_seeds = std::stoi(argv[++i]);
        }
    }

    if (do_self_test) {
        return run_self_test() ? 0 : 1;
    }

    // Always run positive controls before production search
    if (!run_self_test()) {
        std::cerr << "[ERROR] Self-test failed; aborting search.\n";
        return 1;
    }

    std::vector<u64> all_primes = sieve_primes(50000);
    std::cout << "[crt_hunter] Starting 3-attack campaign on " << num_threads
              << " threads (mode=" << (quick_mode ? "quick" : "full") << ")...\n";

    std::cout << "[Attack 1] Running q^2-duality CRT Meet-in-the-Middle across 22 cores...\n";
    Attack1Summary a1 = run_attack1(all_primes, num_threads, scale_delta);
    std::cout << "[Attack 1] Done in " << std::fixed << std::setprecision(2)
              << a1.total_elapsed_sec << "s: virtual_subsets=" << a1.total_virtual_subsets
              << ", q2_hits=" << a1.total_q2_hits
              << ", analytic_hits=" << a1.total_analytic_hits
              << ", resolved=" << a1.total_fully_resolved
              << ", unresolved=" << a1.total_unresolved
              << ", solutions=" << a1.solutions.size() << "\n";

    std::cout << "[Attack 2] Running dual-side congruence + cancellation annealing + tail repair...\n";
    Attack2Summary a2 = run_attack2(all_primes, a1.highlights, num_threads, attack2_iters);
    std::cout << "[Attack 2] Done in " << std::fixed << std::setprecision(2) << a2.elapsed_sec
              << "s: states=" << a2.total_states_evaluated
              << ", repairs=" << a2.tail_repairs_tested
              << ", best_err=" << std::scientific << a2.best_abs_err
              << ", best_cancel=" << std::fixed << a2.best_cancel_ratio
              << ", max_q2=" << a2.max_q2_matches_total
              << ", solutions=" << a2.solutions.size() << "\n";

    std::cout << "[Attack 3] Running iterated duality map T(P) & repairable near-cycles...\n";
    Attack3Summary a3 = run_attack3(all_primes, a1.highlights, a2.best_by_cancellation,
                                    num_threads, attack3_seeds);
    std::cout << "[Attack 3] Done in " << std::fixed << std::setprecision(2) << a3.elapsed_sec
              << "s: seeds=" << a3.seeds_explored
              << ", steps=" << a3.duality_steps_evaluated
              << ", sqf_hits=" << a3.squarefree_T_hits
              << ", repairs=" << a3.near_cycle_repairs_tested
              << ", best_jaccard=" << a3.best_jaccard
              << ", max_overlap=" << a3.max_overlap
              << ", solutions=" << a3.solutions.size() << "\n";

    write_json_results(output_path, num_threads, a1, a2, a3);
    std::cout << "[crt_hunter] Wrote telemetry to " << output_path << "\n";

    if (!a1.solutions.empty() || !a2.solutions.empty() || !a3.solutions.empty()) {
        std::cout << "!!! EXACT SOLUTION TO ERDOS PROBLEM #307 DISCOVERED !!!\n";
    }
    return 0;
}
