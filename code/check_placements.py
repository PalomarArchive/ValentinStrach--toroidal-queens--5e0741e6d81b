"""Every square of the n x n torus shares a row, a column or a diagonal with a queen. Usage: python3 check_placements.py"""
PLACEMENTS = {
    23: "11,18 12,5 10,10 13,13 8,22 15,1 2,21 21,2 1,11 22,12 5,8 18,15",
    25: "6,12 8,9 17,16 19,13 3,10 4,20 21,5 22,15 9,22 12,4 13,21 16,3 0,0",
    29: "14,12 15,17 12,26 17,3 6,15 23,14 9,6 20,23 5,22 24,7 3,9 26,20 7,28 22,1 0,0",
    31: "1,26 30,5 3,23 28,8 5,14 26,17 8,6 23,25 12,19 19,12 14,30 17,1 10,10 21,21 6,3 25,28",
    41: "7,11 11,34 30,7 34,30 2,17 17,39 24,2 39,24 15,23 18,15 23,26 26,18 0,0 3,37 4,3 37,38 38,4 8,19 19,33 22,8 33,22",
}
for n, text in PLACEMENTS.items():
    queens = {tuple(map(int, q.split(","))) for q in text.split()}
    ok = all(any(x == a or y == b or (x - y - a + b) % n == 0 or (x + y - a - b) % n == 0 for a, b in queens)
             for x in range(n) for y in range(n))
    print(f"n={n} queens={len(queens)} dominates={ok}")
    assert ok
