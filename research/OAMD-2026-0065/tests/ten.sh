#!/bin/bash
# Ten candidates (Section 8). Lists all tournaments with nine vertices, adds a vertex with the largest number of wins in all
# possible ways (every tournament with ten vertices arises), looks for a lottery with bound at most L(10) for each of them with
# an integer certificate, and treats the exceptions with m10_exact.py. Needs gcc, and Python with scipy. Usage: ./ten.sh [folder]
set -e
cd "$(dirname "$0")"; W=${1:-$(mktemp -d)}; gcc -O2 -o "$W/canon" canon.c; gcc -O2 -march=native -o "$W/ten" ten.c
echo 0 > "$W/t1"; for m in 1 2 3 4 5 6 7 8; do "$W/canon" $m < "$W/t$m" | sort -u > "$W/t$((m+1))"; done
echo "tournaments with nine vertices: $(wc -l < "$W/t9")"
"$W/ten" 10 5153 1395 0 200000 < "$W/t9" > "$W/exceptions.txt"; python3 m10_exact.py "$W/exceptions.txt"
