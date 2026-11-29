"""Compute maximum Lucas weights independently by 0/1 knapsack."""
def counts(limit):
    result = [-1] * (limit + 1)
    result[0] = 0
    low, high = 2, 1
    while low <= limit:
        for n in range(limit, low - 1, -1):
            if result[n - low] >= 0:
                result[n] = max(result[n], 1 + result[n - low])
        low, high = high, high + low
    return result


if __name__ == "__main__":
    d = counts(607071)
    assert min(d) == 0
    assert d[607068:607072] == [18, 19, 17, 17]
    assert all(n % d[n] == 0 for n in range(607068, 607071))
    for i in range(1, len(d) - 3):
        assert any(d[j] == d[j + 1] for j in range(i, i + 3))
        assert any(j % d[j] for j in range(i, i + 4))
    print("All four-term windows checked through 607071. A three-term run starts at 607068.")
