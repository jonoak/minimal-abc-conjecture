# minimal-abc-conjecture

A standalone Lean 4 slice of an effective ABC theorem and its relative number-field form, extracted from [constantterm/gln](https://github.com/constantterm/gln) at commit `9924a353b78b2920c20fdf585ae0e302d6206451` (Apache 2.0), plus a short kernel-checked bridge, `abc_textbook`, from `AbcNumberFields.abcQEff` to the textbook statement `AbcFoundations.AbcConjecture`.

**Video walkthrough (21 min):** [We Opened the 18-Million-Line Riemann Hypothesis Proof](https://youtu.be/dQ7SHth0qjs) on Folded Vector (covers this ABC slice and its 16 downstream consequences).

The proof is gln's. The bridge, verification files, scripts and docs are ours (see [NOTICE](NOTICE)).

| Target | gln files | gln lines | DAG height | External imports |
|---|---|---|---|---|
| Effective ABC (`AbcConjecture.NumberFields.Effective.Main`) | 2,535 | 316,734 | 201 | 67 |
| Relative number-field form (`AbcConjecture.NumberFields.RelativeDiscriminant.Main`) | 4,144 | 523,980 | 217 | 107 |

The 4,144 files under `AbcConjecture/` are the relative closure. The effective build compiles 2,535 of them, and the relative build adds 1,609 more.

Toolchain: Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Theorems

The textbook statement (`AbcConjecture/Foundations/Statement/AbcConjecture.lean`, from gln):

```lean
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)
```

| Theorem | Origin | Content |
|---|---|---|
| `abc_textbook : AbcFoundations.AbcConjecture` | ours, `VerifySlice.lean` | The textbook inequality above |
| `AbcNumberFields.abcQEff` | gln | Effective form over ℚ: a computable `K : ℕ → ℕ` works at `ε = 1/(n+1)` |
| `AbcNumberFields.uniformEff` | gln | Uniform number-field form; discriminant coefficient is `A(d,n)`, not `(1+ε)` |
| `AbcNumberFields.Relative.abcRelative` | gln | Relative form; discriminant term has coefficient `(1+ε)` |

gln does not state a theorem of type `AbcFoundations.AbcConjecture`; it only defines it. The bridge picks `n` with `1/(n+1) < ε` and uses `radical ≥ 1`.

## Quick start

Needs `elan` and `git`. The toolchain is pinned in `lean-toolchain`.

```bash
lake exe cache get              # prebuilt Mathlib
lake build +VerifySlice         # effective ABC + bridge, prints the axioms
lake build Examples             # 16 unconditional consequences on top of abc_textbook
lake build VerifyRelative       # relative form, prints the axioms

python3 -I scripts/audit_escapes.py --root . --target-theorem abcRelative
```

Always name a target. `lakefile.toml` keeps gln's default targets, which refer to modules outside this slice, so a plain `lake build` is not expected to work.

These commands have not been run from a fresh clone of this package. The measurements below come from the build slices on our test machine.

## Build cost

Machine: AMD MI300X cloud host, 20 cores, 235 GB RAM. Mathlib was already built, so its build time is not included.

| Build | Wall | User CPU (s) | CPU % | Peak RSS (largest single process) | Exit |
|---|---|---|---|---|---|
| ABC Effective, all 2,535 modules | 56:09 | 11,724 | 396% | 7.7 GiB | 1 (only our bridge failed) |
| ABC VerifySlice after the bridge fix (incremental) | 0:07.7 | - | - | 7.7 GiB | 0 |
| ABC RelativeDiscriminant (incremental, 1,609 more modules) | 8:50 | 8,127 | 1830% | 8.3 GiB | 0 |

The effective build ran alongside other heavy work, so treat wall times as upper figures, not clean benchmarks. Peak RSS is for one process; total memory with parallel jobs is higher. See [docs/AUDIT.md](docs/AUDIT.md) for the first-run failure and its fix.

## Verification

`#print axioms`, verbatim:

```
info: VerifySlice.lean:25:0: 'abc_textbook' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifySlice.lean:26:0: 'AbcNumberFields.abcQEff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifySlice.lean:27:0: 'AbcNumberFields.uniformEff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifySlice.lean:28:0: 'AbcNumberFields.natAt_K0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifyRelative.lean:8:0: 'AbcNumberFields.Relative.abcRelative' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Independent Rust kernel (`nanoda`), from `summary_slices.txt`:

```
export-ABC exit:0 1:30.79 9957876  bytes:2104086298
nanoda-ABC exit:0 0:34.85 2613720  | Checked 142931 declarations with no errors 
```

The nanoda export covered `abc_textbook`, `AbcNumberFields.abcQEff` and `AbcNumberFields.uniformEff`. It did **not** cover `abcRelative`.

Textual escape-hatch scan: 0 forbidden hits in both closures.

## Caveats

- **No independent challenge statement.** ABC is not among the 29 named `Results.*` theorems that head gln's `comparator.json` list, and a grep of gln's `Challenge.lean` finds no ABC statement.
- **Human review of definitions is recommended.** A kernel check shows that the proofs match the Lean statements, not that the statements and definitions mean what a number theorist intends.
- **`uniformEff` is weaker** than the usual uniform ABC / Vojta form, because of the `A(d,n)` discriminant coefficient.
- **Constants are explicit but astronomically large** (towers of exponentials).

## Layout

| Path | Contents |
|---|---|
| `AbcConjecture/` | gln sources, verbatim |
| `VerifySlice.lean` | our bridge and axiom printout |
| `VerifyRelative.lean` | our checks for the relative form |
| `Examples/` | 16 downstream unconditional theorems proved on top of `abc_textbook` (Asymptotic FLT, Fermat-Catalan, Beal finiteness, Silverman Non-Wieferich Primes, Pillai, Hall, Erdos-Mollin-Walsh consecutive powerful triples, Szpiro, Granville cubic radical, Mordell finiteness) |
| `scripts/` | closure extractor and escape-hatch scanner |
| `reports/` | closure manifests and audit JSON |
| `docs/AUDIT.md` | statements, build, audit and kernel results |

## Downstream theorems built on top of `abc_textbook` (`Examples/`)

All 7 files under `Examples/` (0 escape hatches, 0 `sorry`) compile cleanly via `lake build Examples` and passed independent **Rust `nanoda 0.4.33`** verification (permitting only `[propext, Classical.choice, Quot.sound]`):

- **Diophantine & prime consequences (9 unconditional theorems; `nanoda`: 143,134 declarations, 0 errors, 34.94s, 2.47 GiB peak RSS):**
  - `Examples/FermatCatalan.lean`: `unconditional_asymptotic_flt`, `unconditional_fermat_catalan`, `unconditional_beal_finiteness`
  - `Examples/NonWieferichPrimes.lean`: `unconditional_infinitely_many_non_wieferich_primes` (for every base `a >= 2`), `unconditional_infinitely_many_non_wieferich_base2`
  - `Examples/PillaiAndHall.lean`: `unconditional_pillai_finite` (for every `k != 0`), `unconditional_hall_conjecture` (exponent `1/2 - eps`)
  - `Examples/ConsecutivePowerful.lean`: `unconditional_consecutive_powerful_triples_finite` (Erdos-Mollin-Walsh finiteness), `unconditional_radical_consecutive_lower_bound`
  - `Examples/UnconditionalAbcConsequences.lean`: wires all 9 theorems directly to `abc_textbook`
- **Elliptic curve & radical consequences (7 unconditional theorems; `nanoda`: 143,158 declarations, 0 errors, 58.62s, 2.31 GiB peak RSS):**
  - `Examples/SzpiroAndGranville.lean` + `Examples/UnconditionalSzpiroAndGranville.lean`: `unconditional_szpiro` (NearlyMinimal integral Weierstrass curves), `unconditional_szpiro_semistable`, `unconditional_szpiro_coprime`, `unconditional_radical_cubic_lower_bound`, `unconditional_powerful_cubic_values_finite`, `unconditional_perfect_power_cubic_values_finite`, and `unconditional_mordell_finite` (`y^2 = x^3 + k` has finitely many integer solutions).

## Companion repositories

- [minimal-riemann-hypothesis](https://github.com/jonoak/minimal-riemann-hypothesis) - 586/649-file RH & Hecke GRH core, downstream GRH proofs, interactive dependency explorer, and MI300X GPU compute lab
- [minimal-resolution-of-singularities](https://github.com/jonoak/minimal-resolution-of-singularities) - 498-file characteristic-zero Resolution of Singularities slice

## License

Apache 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
