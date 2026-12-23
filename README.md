# The last digit of a square root from a pair of primes differing by six

## Original statement

Let $R$ consist of all positive integers $k$ such that $k^2=p+(p+6)$ for some prime $p$ with $p+6$ prime. The least member of $R$ is $4$, with $4^2=5+11$. Every $k\in R$ other than $4$ satisfies $10\mid k$ and $100\mid k^2$.

## Source or original work

Peer Stelldinger and Anna Kathrin Holtwiesche state and prove the theorem in OEIS A401045. The argument separates the exceptional prime five from the other possible final digits.

## Definitions and assumptions

Use positive integer roots. The two primes may have other primes between them.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Square roots of sums of two primes differing by six

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A401/A401045.seq

Paper 6b2b888648baa47a9b8b3e5d / 3 / root

SHA-256: 552668a2719fa3e9e45da1a47dee9e388421b62dbddd617728c86d025c5dce3b

OEIS A401045, revision thirty eight, line seven, divisibility theorem with one exception.

%N A401045 Sexy roots: Numbers k such that k^2 is the sum of a pair of sexy primes (p,p'=p+6).
%C A401045 k^2 = p + (p+6) with p and p+6 prime. Then k = 2m and p = 2m^2 - 3.
%C A401045 Theorem: all terms except a(1) = 4 are divisible by 10, so k^2 is divisible by 100 for every term except 16 = 5 + 11.
%C A401045 Proof: For p = 2 and p = 3, p+6 is composite. For p > 5, p ends in 1, 3, 7 or 9. If p ends in 9, then p+6 ends in 5 and is composite (it is > 5). If p ends in 1 or 3, then p + (p+6) ends in 8 or 2, which is never a square. So p ends in 7, p+6 ends in 3, and k^2 ends in 0. A square ending in 0 has a root ending in 0, so k^2 is divisible by 100. Only p = 5 remains: 5 + 11 = 16.
