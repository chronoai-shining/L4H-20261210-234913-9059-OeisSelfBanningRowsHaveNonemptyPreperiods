# Every A398589 row above two has preperiod at least three

Lean proves that for every row index (k>2) and candidate period (p>0), some zero-based position (tge2) has unequal entries at (t) and (t+p). Therefore a periodic tail can begin only at index three or later. The proof uses the same greedy row as the accepted Lean4Human result. [Original sequence](https://oeis.org/A398589) · [Accepted proof of a nonempty preperiod](https://github.com/lean4human/L4H-20261210-234913-9059-OeisSelfBanningRowsHaveNonemptyPreperiods/pull/2)

The minimum label (k) occurs at every multiple of (k+1). The proof here also shows that label (k+1) occurs at every index (1+m(k+1)^2). Starting after an occurrence of (k+1), the first legal opportunity is (k+2) positions later. If that time is a multiple of (k+1), the minimum label takes the opportunity and (k+1) returns one position later. Iterating through the nonzero residues modulo (k+1) brings the second label back to residue one after exactly ((k+1)^2) steps.

If a period (p) worked at every index (tge2), then (p(k+1)^2) would work there by iteration. That multiple would also preserve the first two entries by the two occurrence formulas. It would be a period from index zero, contradicting the accepted theorem. TrureTuring’s companion proof establishes eventual periodicity, so a least preperiod exists. [Companion proof](https://github.com/the-omega-institute/trureturing/blob/77021a300771e64cc58c0e110f3588fa792dcfef/Problems/oeis-a398589-all-row-eventual-periodicity.md)

For a replay, use the pinned Lean environment from this checkout. Run from the repository root with Bash.

```bash
set -euo pipefail
topic=$(pwd)
target="$topic/lean/targets/proposition"
proof="$topic/lean/proofs/proposition"
research="$topic/research/preperiod-at-least-three"
build=$(mktemp -d)
cd "$topic/lean/environment"
lake exe cache get
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
lean -t 0 -DwarningAsError=true --root="$target" -o "$build/Target.olean" "$target/Target.lean"
lean -t 0 -DwarningAsError=true --root="$proof" -o "$build/Solution.olean" "$proof/Solution.lean"
lean -t 0 -DwarningAsError=true --root="$research" "$research/PreperiodAtLeastThree.lean"
```

Lean 4.35.0 reports `propext`, `Classical.choice` and `Quot.sound` as dependencies. Codex using GPT-6 developed and verified the follow-up. Original additions are provided under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
