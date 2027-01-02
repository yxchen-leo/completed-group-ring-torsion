# Finite checks

Run `python scripts/check_computations.py` from the repository root. In the ancillary package run it from `anc/`. Python 3.10 or later is sufficient. The script runs `computations/check.py` with assertions enabled and compares every output line with `expected.txt`.

* Section 2. The program enumerates all nonzero coefficient arrays on a two-by-two grid modulo 2, 3, 4, 5, 8 and 9. There are 12,727 choices of a maximal occupied position across these arrays. The check applies the two shifts and tests which coefficient remains.
* Section 5. For each prime 2, 3 and 5, each rank parameter from 2 through 5 and each ordered list of exponents in 0 through 3, the script expands all pairwise wedges. It removes the horizontal coordinates and checks disjoint supports and the gcd of each column. This gives 4,080 sets of parameters.
* Section 6. The file `finite_action.py` defines the eight pairs (p, b) listed in Section 7. It works in the integral cyclotomic basis and tests the group law, the shift modulo q, the six integral operators and their factor N. It then evaluates the commutator on each input, applies the two geometric sums with the sign from the word, and tests all 19,008 scaled output positions. The expected nonzero multiple is p²N.

## Comparison with the formal proof

These finite tests use exact integer arithmetic. Section 7 of the paper explains the counts. The Lean modules for the same mathematics are in `lean/` at the project root, or in `anc/lean/` after extracting the ancillary archive.

| Program operation | Corresponding Lean file | What the proof establishes |
| --- | --- | --- |
| Shift to a marked position | `FiniteGridChecks.lean` | Maximality isolates one occupied coefficient. Counting marked arrays gives the total. An array can have two marks. |
| Remove a horizontal wedge | `FiniteWedgeChecks.lean` | Each remaining column has three possible positions. Different pairs have disjoint supports. The divisor of the column is the prime to the smaller exponent. |
| Commute, clear and translate | `FiniteActionChecks.lean` | The word, the sign, the two geometric sums and the six operators give the predicted scaled output on each input. |
| Return cyclotomic coordinates | `FiniteVectorChecks.lean` | Reduction to the integral basis respects the action and gives the unique output vector. |

The Lean proofs treat the identities symbolically and count the indicated input sets. They use no program output. The Python code and its execution are checked here by rerunning the programs and comparing their output.
