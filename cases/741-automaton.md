---
id: TP01-C741-DFA
type: finite-computational-check
depends_on: [TP01-C741-S]
status: independently-cross-checked-small-prefixes
language: en-GB
---

# Checking the counts for 741(i)

This checks the two-colour partition in §6 of the [analytical proof for a fixed partition](741-spectrum.md). Only finite prefixes are tested. [automaton-counts.json](../TP01/verification/automaton-counts.json) retains exact integers. Decimal display can round values close to $1/4$ to $0.25$.

## A counting hazard

An integer can have many representations as the sum of two elements of one colour. Counting all pairs of summands would count an output more than once. Marking sums directly with a Boolean bitset works for small prefixes but becomes prohibitively expensive near $4^{729}$. Instead count base-4 output prefixes and retain only whether at least one decomposition exists.

## Algorithm and invariants

1. Choose enough base-4 positions for $N$, allowing leading zeros. Nonnegative summands cannot exceed the number represented. Each $n<N$ has exactly one output digit string.
2. Read from the most significant digit to the right. Each summand has a pair of substates. A two-bit mask records possible membership in $B_1,B_2$. Another flag tracks whether the first nonzero digit places it in the current interval of that colour. If the leading position is $m=3^k$, the number lies in $[4^m,4^{m+1})$. For leading position $m+1$ allow only a 1, or a 2 followed by a digit below 2. This detects precisely the cutoff below $10·4^m$. No lower digits need comparison. At the units position first determine the colour using the digit sets and the rule modulo 4, considering intervals last. Compute the two colours separately, ignoring dense intervals assigned to the other colour.
3. Let $c$ be the output prefix minus the sum of the two summand prefixes. In a successful completion the lower digits can carry only 0 or 1 into the prefix. At the next digit $d$ enumerate summand digits $a,b$, retaining only states with $c'=4c+d-a-b∈\{0,1\}$. Require $c'=0$ at the end. Initialising $c=0$ excludes overflow. Success is tested only at the end. Intermediate candidates with no possible completion cannot inflate the count.
4. For each output prefix store the **set** of all feasible pairs of summand states with their carries. On reading one output digit take the union of successors over all hidden summand digits. Sorting the interchangeable summands merges states without loss. By induction each output prefix determines a unique set whose elements represent exactly the possible decomposition prefixes. Merging different decompositions preserves eventual existence.
5. Merge output prefixes with the same candidate set and the same comparison result against the prefix of $N$. Weight them by their number. At the end exclude the string equal to $N$ and add the weight of each group with a same-colour witness just once. The previous step preserves existence by sets. This step preserves counts by output prefixes.

The program [digit_automaton.py](../TP01/verification/digit_automaton.py) uses no external library. By default it compares with a snapshot without rewriting files. Check the bitset data first with [finite_cases.py](../TP01/verification/finite_cases.py). A further comparison uses 273 short prefixes and a naive implementation enumerating $n=x+y$ directly. The invariants above still require independent reading. Successful code execution cannot by itself establish the proof.

## Selected output

Put $X=4^m$. The first two data columns give each colour self-sumset’s proportion at $X$. The last three concern only the colour assigned the dense interval in that round.

| $m$ | First colour | Second colour | $20X$ | $\lfloor94X/3\rfloor$ | $33X$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 0.25000000 | 0.50000000 | 0.95000000 | 0.96000000 | 0.91666667 |
| 3 | 0.93750000 | 0.48437500 | 0.97265625 | 0.98204489 | 0.95217803 |
| 9 | 0.27253342 | 0.37198639 | 0.96362629 | 0.97678262 | 0.94046841 |
| 27 | 0.25002434 | 0.25023549 | 0.96251177 | 0.97607135 | 0.93940821 |
| 81 | 0.25000000 | 0.25000000 | 0.96250000 | 0.97606383 | 0.93939394 |
| 243 | 0.25000000 | 0.25000000 | 0.96250000 | 0.97606383 | 0.93939394 |
| 729 | 0.25000000 | 0.25000000 | 0.96250000 | 0.97606383 | 0.93939394 |

Estimates at different cutoffs can differ substantially. Sampling only at $X$ misses an entire oscillation, while sampling only at $20X$ misses an even higher subsequence. The analysis still needs uniform control of arbitrary prefixes.
