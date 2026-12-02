// Compile with c++ -O2 -std=c++17 check_menage.cpp -o check_menage
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Count = std::uint64_t;

// dp[mask] counts partial permutations of the first popcount(mask) rows.
Count count_permutations(int n, int k) {
    const unsigned int full = (1u << n) - 1;
    std::vector<Count> dp(full + 1);
    dp[0] = 1;
    for (unsigned int used = 0; used < full; ++used) {
        const int row = __builtin_popcount(used);
        const unsigned int forbidden = (1u << row) | (1u << ((row + k) % n));
        unsigned int choices = full & ~(used | forbidden);
        while (choices != 0) {
            const unsigned int bit = choices & -choices;
            dp[used | bit] += dp[used];
            choices -= bit;
        }
    }
    return dp[full];
}

int main() {
    // 20! fits in a 64-bit unsigned integer.
    const int limit = 20;
    std::vector<Count> ordinary(limit + 1);
    ordinary[0] = 1;
    int entries = 0;
    int comparisons = 0;
    for (int n = 2; n <= limit; ++n) {
        std::vector<Count> row(n);
        for (int k = 1; k < n; ++k) {
            row[k] = count_permutations(n, k);
        }
        ordinary[n] = row[1];
        for (int k = 1; k < n; ++k) {
            const int cycles = std::gcd(n, k);
            const int length = n / cycles;
            Count coefficient = 1;
            Count total = 0;
            for (int r = 0; 2*r <= cycles; ++r) {
                total += coefficient * ordinary[n - 2*r*length];
                coefficient = coefficient * (cycles - r) / (r + 1);
            }
            if (total != row[k]) {
                std::cerr << "Expansion failed at n=" << n << ", k=" << k << '\n';
                return 1;
            }
            ++entries;
            for (int j = 1; j < n; ++j) {
                if (std::gcd(n, j) >= cycles || (n == 6 && k == 3)) {
                    continue;
                }
                if (row[j] >= row[k]) {
                    std::cerr << "Comparison failed at n=" << n << ", j=" << j
                              << ", k=" << k << '\n';
                    return 1;
                }
                ++comparisons;
            }
        }
        if (n == 6 && (row[1] != 80 || row[2] != 82 || row[3] != 80)) {
            std::cerr << "Exceptional row failed\n";
            return 1;
        }
    }
    std::cout << entries << " permutation counts and " << comparisons
              << " strict comparisons verified for n=2 through " << limit << '\n';
}
