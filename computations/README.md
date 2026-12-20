# Finite checks

Run `python scripts/check_computations.py` from the repository root. In the ancillary package run it from `anc/`. Python 3.10 or later is sufficient. The script runs `computations/check.py` with assertions enabled and compares every output line with `expected.txt`.

* Section 2. The program enumerates all nonzero coefficient arrays on a two-by-two grid modulo 2, 3, 4, 5, 8 and 9. There are 12,727 choices of a maximal occupied position across these arrays. The check applies the two shifts and tests which coefficient remains.
* Section 5. For each prime 2, 3 and 5, each rank parameter from 2 through 5 and each ordered list of exponents in 0 through 3, the script expands all pairwise wedges. It removes the horizontal coordinates and checks disjoint supports and the gcd of each column. This gives 4,080 sets of parameters.
* Section 6. The file `finite_action.py` defines the eight pairs (p, b) listed in Section 7. It works in the integral cyclotomic basis and tests the group law, the shift modulo q, the six integral operators and their factor N. It then evaluates the commutator on each input, applies the two geometric sums with the sign from the word, and tests all 19,008 scaled output positions. The expected nonzero multiple is p²N.

These finite tests use exact integer arithmetic. The proofs for arbitrary parameters and the infinite group constructions are in the paper. The Lean results on the grid have their own hypotheses in `lean/Challenge.lean`.
