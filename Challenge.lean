module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors

public section

/-!
# Advertised Statements — Effective Finiteness of Restricted Odd Perfect Numbers
# Under the `abc` Conjecture and an Obstruction to Joint Radical Bounds

This is the small, trusted statement surface a mathematical reader should audit.
All eight statements use exclusively standard Mathlib definitions
(`Nat.Perfect`, `Odd`, `Nat.Prime`, `Nat.Coprime`, `Nat.primeFactors`,
`Nat.factorization`, `ArithmeticFunction.sigma`, `Finset.prod`, `Finset.filter`,
`Finset.orderEmbOfFin`, `Set.Finite`, `MvPolynomial`, `MvPolynomial.aeval`,
`Real.rpow`), with zero custom definitions and zero global axioms: every
conditional hypothesis (effective `abc`, standard `abc`, or rational
`JointRadicalBound`) is passed explicitly as a theorem parameter.

Notation across all statements: for an odd perfect number in Euler's canonical
form `n = p ^ α * m ^ 2` (`Nat.Prime p`, `Nat.Coprime p m`, `p % 4 = 1`,
`α % 4 = 1`), the index is `d = ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α`,
its radical is `∏ r ∈ d.primeFactors, r`, and its prime-factor count is
`d.primeFactors.card`.
-/

/-- **Theorem 1 (Complete elimination of `m < p ^ α` for `α ≥ 9` and `p ≡ 5 [MOD 12]`
under effective `abc`, zero `Poly = 0`):**
Assuming effective `abc` with constant function `K : ℝ → ℝ`, every odd perfect
number `n = p ^ α * m ^ 2` satisfying `m < p ^ α` and `p % 3 = 2` obeys:
- `17 ≤ α → (n : ℝ) < K (1 / 24) ^ 121`,
- `13 ≤ α → (n : ℝ) < K (1 / 48) ^ 113 ∧ (n : ℝ) < K (1 / 24) ^ 576`,
- `9 ≤ α → (n : ℝ) < K (1 / 96) ^ 1220`. -/
theorem OddPerfectABC.lock_b_p_mod_three_eq_two
    (K : ℝ → ℝ)
    (hABC : ∀ ε : ℝ, 0 < ε → 0 < K ε ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < K ε * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε))
    (n p α m : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : Nat.Prime p) (hcop : Nat.Coprime p m) (hp4 : p % 4 = 1) (hα4 : α % 4 = 1)
    (hn : n = p ^ α * m ^ 2) (hm_lt : m < p ^ α) (hp32 : p % 3 = 2) :
    (17 ≤ α → (n : ℝ) < K (1 / 24) ^ 121) ∧
    (13 ≤ α → (n : ℝ) < K (1 / 48) ^ 113 ∧ (n : ℝ) < K (1 / 24) ^ 576) ∧
    (9 ≤ α → (n : ℝ) < K (1 / 96) ^ 1220) := by
  sorry

/-- **Theorem 2 (Effective finiteness for bounded index radical `rad(d) ≤ R` and
`S`-smooth index `d` under `abc`, all `α ≥ 1` and arbitrary `ω(n)`):**
- Under effective `abc` with `K`, for every `R : ℕ` there exists `B : ℕ` such
  that every odd perfect number `n = p ^ α * m ^ 2` whose index
  `d = σ₁(m ^ 2) / p ^ α` satisfies `rad(d) ≤ R` obeys `n < B`.
- Under the standard (ineffective) `abc` conjecture, for every `R : ℕ` and
  every finite set of primes `S : Finset ℕ`, both the set of odd perfect
  numbers with `rad(d) ≤ R` and the set of odd perfect numbers with
  `d.primeFactors ⊆ S` are finite. -/
theorem OddPerfectABC.bounded_radical_index (R : ℕ) (S : Finset ℕ) :
    (∀ (K : ℝ → ℝ),
      (∀ ε : ℝ, 0 < ε → 0 < K ε ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < K ε * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε)) →
      ∃ B : ℕ, ∀ (n p α m : ℕ), Odd n → Nat.Perfect n →
        Nat.Prime p → Nat.Coprime p m → p % 4 = 1 → α % 4 = 1 →
        n = p ^ α * m ^ 2 →
        (∏ r ∈ (ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α).primeFactors, r) ≤ R →
        n < B) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < K * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε)) →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ p α m : ℕ,
        Nat.Prime p ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ α % 4 = 1 ∧
        n = p ^ α * m ^ 2 ∧
        (∏ r ∈ (ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α).primeFactors, r) ≤ R}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ p α m : ℕ,
        Nat.Prime p ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ α % 4 = 1 ∧
        n = p ^ α * m ^ 2 ∧
        (ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α).primeFactors ⊆ S}.Finite) := by
  sorry

/-- **Theorem 3 (Complete effective finiteness of `α = 1, ω(d) = 2` under `abc`,
with unbounded `d`, `rad(d)`, and `ω(n)`):**
- Under effective `abc` with `K`, there exists `B : ℕ` bounding every odd
  perfect number `n = p * m ^ 2` whose index `d = σ₁(m ^ 2) / p` has exactly
  two distinct prime factors (`d.primeFactors.card = 2`).
- Under the standard `abc` conjecture, the set of such odd perfect numbers is
  finite. -/
theorem OddPerfectABC.alpha_one_omega_two_finite :
    let S₂ : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ p m : ℕ,
        Nat.Prime p ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ n = p * m ^ 2 ∧
        (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors.card = 2}
    (∀ (K : ℝ → ℝ),
      (∀ ε : ℝ, 0 < ε → 0 < K ε ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < K ε * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε)) →
      (∃ B : ℕ, ∀ n ∈ S₂, n < B) ∧ S₂.Finite) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < K * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε)) →
      S₂.Finite) := by
  sorry

/-- **Theorem 4 (Effective finiteness of `α = 1, ω(d) = 3, e₀ ∈ {1, 4}` under `abc`,
for all `q₀`, all cofactors `g ≥ 1`, and arbitrary `ω(n)`):**
For `e₀ ∈ {1, 4}`, let `S(e₀)` be the set of odd perfect numbers `n = p * m ^ 2`
whose index `d = σ₁(m ^ 2) / p` has `3` distinct prime factors and whose unique
Euler-prime generator `q₀ ∈ m.primeFactors` (`p ∣ σ₁(q₀ ^ (2 * v_{q₀}(m)))`)
has exponent `v_{q₀}(m) = e₀`. Under effective `abc` with `K`:
- if `e₀ = 1`, then `rad(d) < K (1 / 480) ^ 317` and `S(1)` is effectively
  bounded and finite;
- if `e₀ = 4`, then
  `rad(d) < max (9 ^ 21 * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169)`
  and `S(4)` is effectively bounded and finite.
Under the standard `abc` conjecture, both `S(1)` and `S(4)` are finite. -/
theorem OddPerfectABC.alpha_one_omega_three_e0_one_four_finite :
    let S₁ : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ p m : ℕ,
        Nat.Prime p ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ n = p * m ^ 2 ∧
        (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors.card = 3 ∧
        ∃ q₀ ∈ m.primeFactors,
          p ∣ ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) ∧
          m.factorization q₀ = 1}
    let S₄ : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ p m : ℕ,
        Nat.Prime p ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ n = p * m ^ 2 ∧
        (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors.card = 3 ∧
        ∃ q₀ ∈ m.primeFactors,
          p ∣ ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) ∧
          m.factorization q₀ = 4}
    (∀ (K : ℝ → ℝ),
      (∀ ε : ℝ, 0 < ε → 0 < K ε ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < K ε * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε)) →
      (∀ (n p m : ℕ), Odd n → Nat.Perfect n →
        Nat.Prime p → Nat.Coprime p m → p % 4 = 1 → n = p * m ^ 2 →
        (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors.card = 3 →
        (∃ q₀ ∈ m.primeFactors,
          p ∣ ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) ∧
          m.factorization q₀ = 1) →
        ((∏ r ∈ (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors, r : ℕ) : ℝ) <
          K (1 / (480 : ℝ)) ^ 317) ∧
      (∀ (n p m : ℕ), Odd n → Nat.Perfect n →
        Nat.Prime p → Nat.Coprime p m → p % 4 = 1 → n = p * m ^ 2 →
        (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors.card = 3 →
        (∃ q₀ ∈ m.primeFactors,
          p ∣ ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) ∧
          m.factorization q₀ = 4) →
        ((∏ r ∈ (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors, r : ℕ) : ℝ) <
          max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169)) ∧
      (∃ B₁ : ℕ, ∀ n ∈ S₁, n < B₁) ∧ S₁.Finite ∧
      (∃ B₄ : ℕ, ∀ n ∈ S₄, n < B₄) ∧ S₄.Finite) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < K * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε)) →
      S₁.Finite ∧ S₄.Finite) := by
  sorry

/-- **Theorem 5 (Independent effective `abc` bound on the Dris narrow band
`α = 1, m < p`):**
Assuming effective `abc` with `K`, any odd perfect number `n = p * m ^ 2` with
`m < p` has a prime factor `q ∣ m` with `8 ≤ v_q(m)` such that for every
`0 < ε < 6 / 11`, `q ^ (2 * v_q(m)) < K ε ^ (16 / (6 - 11 * ε))` and
`n < K ε ^ (48 / (6 - 11 * ε))`, and in particular `n < K (2 / 11) ^ 12`,
`28561 < K (2 / 11)`, `n < K (4 / 11) ^ 24`, and `n < K (1 / 2) ^ 96`. -/
theorem OddPerfectABC.dris_narrow_band_abc
    (K : ℝ → ℝ)
    (hABC : ∀ ε : ℝ, 0 < ε → 0 < K ε ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < K ε * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε))
    (n p m : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : Nat.Prime p) (hcop : Nat.Coprime p m) (hp4 : p % 4 = 1)
    (hn : n = p * m ^ 2) (hm_lt : m < p) :
    ∃ q ∈ m.primeFactors,
      8 ≤ m.factorization q ∧
      (∀ ε : ℝ, 0 < ε → ε < 6 / 11 →
        (q : ℝ) ^ (2 * m.factorization q) < K ε ^ (16 / (6 - 11 * ε)) ∧
        (n : ℝ) < K ε ^ (48 / (6 - 11 * ε))) ∧
      (q : ℝ) ^ (2 * m.factorization q) < K (2 / 11) ^ 4 ∧
      (n : ℝ) < K (2 / 11) ^ 12 ∧
      (28561 : ℝ) < K (2 / 11) ∧
      (q : ℝ) ^ (2 * m.factorization q) < K (4 / 11) ^ 8 ∧
      (n : ℝ) < K (4 / 11) ^ 24 ∧
      (q : ℝ) ^ (2 * m.factorization q) < K (1 / 2) ^ 32 ∧
      (n : ℝ) < K (1 / 2) ^ 96 := by
  sorry

/-- **Theorem 6 (Closure of all bounded `ω(d) ≤ K_d` strata under rational
`JointRadicalBound`, all `α ≥ 1` and arbitrary `ω(n)`):**
Assuming the rational multi-equation joint radical bound, for every `K_d : ℕ`
there exist five explicit families of nonzero rational polynomials and a
uniform bound `B : ℕ` such that every odd perfect number `n = p ^ α * m ^ 2`
whose index `d = σ₁(m ^ 2) / p ^ α` has `k ≤ K_d` distinct prime factors
(enumerated by an injection `q : Fin k → ℕ`) and whose canonical rational
evaluation points avoid the corresponding zero loci satisfies `n < B`. -/
theorem OddPerfectABC.bounded_omega_d_of_joint_radical
    (hJ : ∀ (k : ℕ) (η : ℝ), 0 < η →
      ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
        ∀ (a b c : Fin k → ℕ),
          (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
          (∀ i, Nat.Coprime (a i) (b i)) →
          MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
          (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
            C * ((∏ r ∈ (∏ i : Fin k, a i * b i * c i).primeFactors, r : ℕ) : ℝ))
    (K_d : ℕ) :
    ∃ (Poly_3A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_std : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_ext : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (B : ℕ),
      (∀ k, Poly_3A k ≠ 0) ∧ (∀ k, Poly_std k ≠ 0) ∧ (∀ k, Poly_ext k ≠ 0) ∧
      (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n p α m : ℕ), Odd n → Nat.Perfect n →
        Nat.Prime p → Nat.Coprime p m → p % 4 = 1 → α % 4 = 1 →
        n = p ^ α * m ^ 2 →
        let d := ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α
        ∀ (k : ℕ) (q : Fin k → ℕ),
          k ≤ K_d →
          Function.Injective q →
          Finset.image q Finset.univ = d.primeFactors →
          let stdPt : Fin k → ℚ :=
            fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))
          (5 ≤ α →
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((p : ℚ) ^ (α + 1))) stdPt)
              (Poly_3A k) ≠ 0) →
          (α = 1 → MvPolynomial.aeval stdPt (Poly_std k) ≠ 0) →
          (α = 1 → ∀ r ∈ m.primeFactors, r ∉ d.primeFactors →
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((r : ℚ) ^ (2 * m.factorization r + 1))) stdPt)
              (Poly_ext k) ≠ 0) →
          (α = 1 → ∀ i₀ : Fin k,
            p ∣ ArithmeticFunction.sigma 1 ((q i₀) ^ (2 * m.factorization (q i₀))) →
            let mixPt : Fin k → ℚ := fun i ↦
              if i = i₀ then
                let q₀ := q i₀
                let g := ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) / p
                ((g * (q₀ - 1) - 1 : ℕ) : ℚ) / ((g * (q₀ - 1) * (p + 1) : ℕ) : ℚ)
              else
                stdPt i
            MvPolynomial.aeval mixPt (Poly_B k) ≠ 0) →
          (α = 1 → ∀ i₀ : Fin k,
            p ∣ ArithmeticFunction.sigma 1 ((q i₀) ^ (2 * m.factorization (q i₀))) →
            ∀ r ∈ m.primeFactors, r ∉ d.primeFactors →
            q i₀ ∣ ArithmeticFunction.sigma 1 (r ^ (2 * m.factorization r)) →
            let mixPt : Fin k → ℚ := fun i ↦
              if i = i₀ then
                let q₀ := q i₀
                let g := ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) / p
                ((g * (q₀ - 1) - 1 : ℕ) : ℚ) / ((g * (q₀ - 1) * (p + 1) : ℕ) : ℚ)
              else
                stdPt i
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((r : ℚ) ^ (2 * m.factorization r + 1))) mixPt)
              (Poly_A k) ≠ 0) →
          n < B := by
  sorry

/-- **Theorem 7 (Closure of `α = 5, m < p ^ 5` and `m < p ^ 8` under rational
`JointRadicalBound`, with arbitrary `ω(d)` and `ω(n)`):**
Assuming the rational multi-equation joint radical bound, there exist nonzero
polynomials `Poly r ∈ ℚ[X₀, ..., X_r]` and bounds `B₅, B₈ : ℕ` such that every
odd perfect number `n = p ^ 5 * m ^ 2` whose canonical Euler-preimage
evaluation point avoids `Poly |S_p| = 0` (where
`S_p = {q ∈ m.primeFactors | p ∣ σ₁(q ^ (2 * v_q(m)))}`) satisfies
`m < p ^ 5 → n < B₅` and `m < p ^ 8 → n < B₈`. -/
theorem OddPerfectABC.lock_b_alpha_five_of_joint_radical
    (hJ : ∀ (k : ℕ) (η : ℝ), 0 < η →
      ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
        ∀ (a b c : Fin k → ℕ),
          (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
          (∀ i, Nat.Coprime (a i) (b i)) →
          MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
          (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
            C * ((∏ r ∈ (∏ i : Fin k, a i * b i * c i).primeFactors, r : ℕ) : ℝ)) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B₅ B₈ : ℕ),
      (∀ r, Poly r ≠ 0) ∧
      ∀ (n p m : ℕ), Odd n → Nat.Perfect n →
        Nat.Prime p → Nat.Coprime p m → p % 4 = 1 → n = p ^ 5 * m ^ 2 →
        let S_p : Finset ℕ :=
          m.primeFactors.filter
            (fun q ↦ p ∣ ArithmeticFunction.sigma 1 (q ^ (2 * m.factorization q)))
        let emb := S_p.orderEmbOfFin rfl
        let pt : Fin (S_p.card + 1) → ℚ :=
          Fin.cases ((1 : ℚ) / ((p : ℚ) ^ 6))
            (fun i ↦ (1 : ℚ) / ((emb i : ℚ) ^ (2 * m.factorization (emb i) + 1)))
        MvPolynomial.aeval pt (Poly S_p.card) ≠ 0 →
        (m < p ^ 5 → n < B₅) ∧ (m < p ^ 8 → n < B₈) := by
  sorry

/-- **Theorem 8 (Strict necessity and black-box obstruction of `P = 0` for
`k ≥ 2` in `JointRadicalBound`):**
1. *Strict necessity (unconditional):* for every `k ≥ 2`, there exists no
   constant `C > 0` such that
   `(∏ i : Fin k, (c i : ℝ)) ^ (1 - 1 / 4) ≤ C * rad(∏ i, a i * b i * c i)`
   holds for all `k`-tuples of positive coprime triples `a i + b i = c i`.
2. *Adversarial black-box vanishing:* given any valid rational
   `JointRadicalBound` witness, for every `k : ℕ` and `η > 0` there exist a
   nonzero polynomial `P_adv ∈ ℚ[X₀, ..., X_{k-1}]` and `C > 0` still
   satisfying the joint radical bound at `(k, η)` while vanishing at every
   `x : Fin k → ℚ` having any coordinate `x i = 1 / 27`. -/
theorem OddPerfectABC.joint_radical_bound_poly_obstruction :
    (∀ k : ℕ, 2 ≤ k →
      ¬ ∃ C : ℝ, 0 < C ∧
        ∀ (a b c : Fin k → ℕ),
          (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
          (∀ i, Nat.Coprime (a i) (b i)) →
          (∏ i : Fin k, (c i : ℝ)) ^ (1 - (1 : ℝ) / 4) ≤
            C * ((∏ r ∈ (∏ i : Fin k, a i * b i * c i).primeFactors, r : ℕ) : ℝ)) ∧
    ((∀ (k : ℕ) (η : ℝ), 0 < η →
        ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
          ∀ (a b c : Fin k → ℕ),
            (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
            (∀ i, Nat.Coprime (a i) (b i)) →
            MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
            (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
              C * ((∏ r ∈ (∏ i : Fin k, a i * b i * c i).primeFactors, r : ℕ) : ℝ)) →
      ∀ (k : ℕ) (η : ℝ), 0 < η →
        ∃ (P_adv : MvPolynomial (Fin k) ℚ) (C : ℝ), P_adv ≠ 0 ∧ 0 < C ∧
          (∀ (a b c : Fin k → ℕ),
            (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
            (∀ i, Nat.Coprime (a i) (b i)) →
            MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P_adv ≠ 0 →
            (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
              C * ((∏ r ∈ (∏ i : Fin k, a i * b i * c i).primeFactors, r : ℕ) : ℝ)) ∧
          (∀ x : Fin k → ℚ, (∃ i : Fin k, x i = 1 / 27) →
            MvPolynomial.aeval x P_adv = 0)) := by
  sorry
