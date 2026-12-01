#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using Integer = std::int64_t;
// Generate unsigned subset sums, preserving repeated values for distinct subsets.
void check_right(const std::vector<Integer>& weights, std::size_t end, Integer target,
                 const std::vector<Integer>& left, Integer& solutions) {
    if (end == weights.size()) {
        auto bounds = std::equal_range(left.begin(), left.end(), target);
        solutions += bounds.second - bounds.first;
        return;
    }
    check_right(weights, end + 1, target, left, solutions);
    check_right(weights, end + 1, target - weights[end], left, solutions);
}
int main() {
    std::size_t count;
    while (std::cin >> count) {
        std::vector<Integer> weights(count);
        Integer total = 0;
        for (auto& weight : weights) { std::cin >> weight; total += weight; }
        if (total % 2) {std::cout << "0\n"; continue;}
        auto split = (count + 1) / 2;
        std::vector<Integer> left{0};
        left.reserve(std::size_t(1) << split);
        for (std::size_t i = 0; i < split; ++i) {
            auto size = left.size();
            for (std::size_t j = 0; j < size; ++j) left.push_back(left[j] + weights[i]);
        }
        std::sort(left.begin(), left.end());
        Integer solutions = 0;
        check_right(weights, split, total / 2, left, solutions);
        std::cout << solutions << std::endl;
    }
}
