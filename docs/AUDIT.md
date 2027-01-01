# Audit: ABC slice of gln commit 9924a353

Full commit: `9924a353b78b2920c20fdf585ae0e302d6206451`.

## 1. Closure

| Entry | Files | Lines | DAG height | Max distance from entry | External imports |
|---|---|---|---|---|---|
| `AbcConjecture.NumberFields.Effective.Main` | 2,535 | 316,734 | 201 | 19 | 67 |
| `AbcConjecture.NumberFields.RelativeDiscriminant.Main` | 4,144 | 523,980 | 217 | 19 | 107 |

`GaussianModel/AbcAndZeta` (20 files) is not where the ABC headline lives; it was not sliced.

## 2. Escape hatches

`scripts/audit_escapes.py` is a textual scan with comments and strings stripped. It looks for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `skipKernelTC`, `addDeclWithoutChecking`, `run_cmd`, `elab`, `elab_rules`.

| Scope | Files | Lines | Forbidden | Informational |
|---|---|---|---|---|
| ABC Effective | 2,535 | 316,734 | 0 | local tactic macros: 15 macro, 2 macro_rules, 2 syntax |
| ABC RelativeDiscriminant | 4,144 | 523,980 | 0 | see the scan output |

The scan complements the kernel check; it does not replace it.

## 3. Statements

### Textbook form

```lean
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)
```

This is the standard Masser-Oesterle inequality over positive integers, with Mathlib's `UniqueFactorizationMonoid.radical`.

gln never states a theorem of type `AbcFoundations.AbcConjecture`. A grep of the whole repo finds only the `def`.

### What gln proves (effective form)

```lean
def natRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NatAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) ^ (1 + ε)

def AbcQEff : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NatAt (1 / (n + 1)) (K n)

theorem abcQEff : AbcVojtaHyperbolicity.AbcQEff
```

### Our bridge

`abc_textbook : AbcFoundations.AbcConjecture` in `VerifySlice.lean` is written by us, not by gln. It picks `n` with `1/(n+1) < ε` and uses `radical ≥ 1`. It compiles on the standard three axioms.

### Number fields

`uniformEff : UniformEff`: `ht x ≤ (1+ε) * normalizedLogRadical x + A(d,n) * (1 + log|discr F|)`, for `[F:ℚ] = d`. The discriminant coefficient is `A`, not `(1+ε)`, so this is weaker than the usual uniform ABC / Vojta form.

`abcRelative : AbcRelative` (separate, larger closure): the discriminant term has coefficient `(1+ε)`.

```lean
def RelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (normalizedLogRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)
def AbcRelative : Prop := ∀ r n : ℕ, RelativeAt r n (tower 3 (...)) (tower 2 (...))
```

Here `ht x = logHeight₁ x / [F:ℚ]` and `normalizedLogRadical x = Σ log N(v) / [F:ℚ]` over primes where `x` or `x - 1` has nontrivial valuation. The `(...)` arguments are abbreviated.

### Non-vacuity

The quantifiers range over ordinary coprime triples and number field elements, so there is no empty-domain loophole. The constants are explicit but astronomically large (towers of exponentials).

## 4. Build

Machine: AMD MI300X cloud host, 20 cores, 235 GB RAM, Lean 4.34.1, Mathlib `d13f23b7`. `lakefile.toml` is gln's own, verbatim, plus one `VerifySlice` lean_lib. Mathlib packages were hardlinked from a prebuilt repo.

| Build | Wall | User CPU (s) | CPU % | Peak RSS (largest single process) | Exit |
|---|---|---|---|---|---|
| ABC Effective, all 2,535 modules | 56:09 | 11,724 | 396% | 7.7 GiB | 1 (only our bridge failed) |
| ABC VerifySlice after the bridge fix (incremental) | 0:07.7 | - | - | 7.7 GiB | 0 |
| ABC RelativeDiscriminant (incremental, 1,609 more modules) | 8:50 | 8,127 | 1830% | 8.3 GiB | 0 |

- The long effective build ran at the same time as another long build and other work (load average up to 83), so wall times are upper figures.
- The first ABC run failed on one wrong lemma name (`Nat.primeFactors_eq_natPrimeFactors`) in our bridge; the gln modules all built. The fix was `Nat.radical_eq_prod_primeFactors` plus its import.

## 5. `#print axioms` (verbatim)

```
info: VerifySlice.lean:25:0: 'abc_textbook' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifySlice.lean:26:0: 'AbcNumberFields.abcQEff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifySlice.lean:27:0: 'AbcNumberFields.uniformEff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifySlice.lean:28:0: 'AbcNumberFields.natAt_K0' depends on axioms: [propext, Classical.choice, Quot.sound]
info: VerifyRelative.lean:8:0: 'AbcNumberFields.Relative.abcRelative' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. Rust `nanoda` kernel

From `summary_slices.txt`, verbatim:

```
export-ABC exit:0 1:30.79 9957876  bytes:2104086298
nanoda-ABC exit:0 0:34.85 2613720  | Checked 142931 declarations with no errors 
```

The fields are exit code, wall time, peak RSS in kbytes, then export size in bytes or the checker's message.

The export command was `lean4export "VerifySlice" -- abc_textbook AbcNumberFields.abcQEff AbcNumberFields.uniformEff`.

Checker output:

```
theorem abc_textbook : AbcFoundations.AbcConjecture := _

theorem AbcNumberFields.abcQEff : AbcVojtaHyperbolicity.AbcQEff := _

theorem AbcNumberFields.uniformEff : AbcVojtaHyperbolicity.UniformEff := _

axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

Checked 142931 declarations with no errors
```

## 7. Not covered

- `abcRelative` was checked by the Lean build and `#print axioms`, but was not in the nanoda export. `natAt_K0` was not named as an export target.
- ABC is not among the 29 named `Results.*` theorems that head gln's `comparator.json` list, and a grep of `Challenge.lean` finds no ABC statement. There is no independent challenge-file restatement.
- Human review of the statements and the definitions they depend on is recommended.
