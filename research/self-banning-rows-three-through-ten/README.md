# Nonempty preperiods in rows 3 through 10 of A398589

Lean proves that no positive period works from the first term of any row indexed from 3 through 10. The theorem `A398589.rowsThreeThroughTenNoPeriod` uses the greedy row from the admitted target at commit `0b221137b003f5bea58d73b358324bd5b380b0d6`. The claim for all rows above 2 remains open. [Admitted proposition](https://github.com/lean4human/L4H-20261210-234913-9059-OeisSelfBanningRowsHaveNonemptyPreperiods/blob/0b221137b003f5bea58d73b358324bd5b380b0d6/lean/targets/proposition/Target.lean) · [Weinstein’s OEIS entry](https://oeis.org/A398589)

For each row, the certificate supplies a finite prefix and one repeating block. At a time with chosen label (v), the greedy rule only needs to look back (v) steps. It checks that (v) is available and that every smaller eligible label is banned. Lean checks this condition on the prefix and an entire period after the bounded lookback lies within the repeating part. Shifting by one period extends the check to every later time. Induction on time identifies the checked sequence with the admitted greedy row. A mismatch between an initial term and a later term at the same residue modulo the tail period excludes every proposed pure period.

| Row | Verified tail starts at index | Tail period used | Initial index with a mismatch |
| ---: | ---: | ---: | ---: |
| 3 | 57 | 32 | 2 |
| 4 | 167 | 300 | 3 |
| 5 | 114 | 216 | 2 |
| 6 | 259 | 1176 | 4 |
| 7 | 1267 | 512 | 2 |
| 8 | 1735 | 810 | 3 |
| 9 | 1631 | 2000 | 2 |
| 10 | 2107 | 726 | 3 |

The table uses zero-based indices. The certificate only needs a valid tail period and cut. TrureTuring proved eventual periodicity for every row, which addresses the other conjecture in the entry. The argument for the minimum legal label draws on that proof. [Prior Lean result and source attribution](https://github.com/the-omega-institute/trureturing/blob/dcc291b54c81092a53e9dbbf9ca00347910879cf/D5/S3/Combinatorics/OeisA398589EventualPeriodicity.lean)

The repository pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. To replay, run from the repository root with Bash and the pinned Mathlib build available in the repository’s Lean environment.

```bash
set -euo pipefail
topic_root=$(pwd)
proof_dir="$topic_root/research/self-banning-rows-three-through-ten"
proof_build=$(mktemp -d)
cd "$topic_root/lean/environment"
lake exe cache get
export LEAN_PATH="$proof_build:$(lake env printenv LEAN_PATH)"
lean -t 0 -DwarningAsError=true --root="$topic_root/lean/targets/proposition" \
  -o "$proof_build/Target.olean" "$topic_root/lean/targets/proposition/Target.lean"
for module in Certificate AdmittedRow Row{3..10}; do
  lean -t 0 -DwarningAsError=true --root="$proof_dir" \
    -o "$proof_build/$module.olean" "$proof_dir/$module.lean"
done
lean -t 0 -DwarningAsError=true --root="$proof_dir" "$proof_dir/RowsThreeThroughTen.lean"
```

Lean’s axiom report for the combined theorem lists `propext`, `Classical.choice` and `Quot.sound`. Codex using GPT-6 prepared the certificate and checked the eight cases. Original additions in this directory are available under the repository’s Apache 2.0 license.
