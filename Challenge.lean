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

Small, trusted statement surface using exclusively standard Mathlib definitions,
zero custom definitions, and zero global axioms: every conditional hypothesis
(effective `abc`, standard `abc`, or rational `JointRadicalBound`) is passed
explicitly as a theorem parameter. By Euler's theorem, every odd perfect number
admits a unique decomposition `n = p ^ α * m ^ 2` with `Nat.Prime p`,
`Nat.Coprime p m`, `p % 4 = 1`, and `α % 4 = 1`; its index is
`d = ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α`, with radical
`∏ r ∈ d.primeFactors, r` and prime-factor count `d.primeFactors.card`.
-/

/-- **Theorem 1:** Under effective `abc` with `K : ℝ → ℝ`, any odd perfect number
`n = p ^ α * m ^ 2` with `m < p ^ α` and `p % 3 = 2` (`p % 12 = 5`) obeys the
explicit bounds `n < K (1 / 24) ^ 121` (`α ≥ 17`), `n < K (1 / 48) ^ 113` and
`n < K (1 / 24) ^ 576` (`α ≥ 13`), and `n < K (1 / 96) ^ 1220` (`α ≥ 9`). -/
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

/-- **Theorem 2:** For any `R : ℕ` and any finite set `S : Finset ℕ`: under
effective `abc` with `K`, there exists a uniform bound `B : ℕ` (constructed
explicitly from `R` and `K (1 / 6)` in `Solution`) bounding all odd perfect
numbers `n = p ^ α * m ^ 2` with `rad(d) ≤ R`; under standard `abc`, both
`{n | rad(d) ≤ R}` and `{n | d.primeFactors ⊆ S}` are finite. -/
theorem OddPerfectABC.bounded_radical_index (R : ℕ) (S : Finset ℕ) :
    (∀ (K : ℝ → ℝ),
      (∀ ε : ℝ, 0 < ε → 0 < K ε ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < K ε * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε)) →
      ∃ B : ℕ, ∀ (n p α m : ℕ), Odd n → Nat.Perfect n →
        Nat.Prime p → Nat.Coprime p m → p % 4 = 1 → α % 4 = 1 → n = p ^ α * m ^ 2 →
        (∏ r ∈ (ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α).primeFactors, r) ≤ R → n < B) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < K * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε)) →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ p α m : ℕ, Nat.Prime p ∧ Nat.Coprime p m ∧
        p % 4 = 1 ∧ α % 4 = 1 ∧ n = p ^ α * m ^ 2 ∧
        (∏ r ∈ (ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α).primeFactors, r) ≤ R}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ p α m : ℕ, Nat.Prime p ∧ Nat.Coprime p m ∧
        p % 4 = 1 ∧ α % 4 = 1 ∧ n = p ^ α * m ^ 2 ∧
        (ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α).primeFactors ⊆ S}.Finite) := by
  sorry

/-- **Theorem 3:** Under effective `abc` with `K`, there exists a uniform bound
`B : ℕ` (constructed explicitly in `Solution` from `K (1/6)`, `K (1/24)`,
`K (1/239)`) bounding all odd perfect numbers `n = p * m ^ 2` with `ω(d) = 2`,
and their set `S₂` is finite; under standard `abc`, `S₂` is finite. -/
theorem OddPerfectABC.alpha_one_omega_two_finite :
    let S₂ : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ p m : ℕ, Nat.Prime p ∧ Nat.Coprime p m ∧
        p % 4 = 1 ∧ n = p * m ^ 2 ∧ (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors.card = 2}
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

/-- **Theorem 4:** For `n = p * m ^ 2` with `ω(d) = 3` and Euler-generator
exponent `v_{q₀}(m) = e₀ ∈ {1, 4}` (all `q₀`, cofactors `g ≥ 1`, and `ω(n)`):
under effective `abc` with `K`, explicit radical bounds hold directly in the
statement (`K (1 / 480) ^ 317` for `e₀ = 1`, and `max (9 ^ 21 * (max (K (1/24)) 1) ^ 33)
((max (K (1/96)) 1) ^ 169)` for `e₀ = 4`), together with existential uniform
bounds `B₁, B₄ : ℕ` (constructed explicitly in `Solution`) and finiteness; under
standard `abc`, both `S₁` and `S₄` are finite. -/
theorem OddPerfectABC.alpha_one_omega_three_e0_one_four_finite :
    let S₁ : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ p m : ℕ, Nat.Prime p ∧ Nat.Coprime p m ∧
        p % 4 = 1 ∧ n = p * m ^ 2 ∧
        (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors.card = 3 ∧
        ∃ q₀ ∈ m.primeFactors,
          p ∣ ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) ∧ m.factorization q₀ = 1}
    let S₄ : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ p m : ℕ, Nat.Prime p ∧ Nat.Coprime p m ∧
        p % 4 = 1 ∧ n = p * m ^ 2 ∧
        (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors.card = 3 ∧
        ∃ q₀ ∈ m.primeFactors,
          p ∣ ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) ∧ m.factorization q₀ = 4}
    (∀ (K : ℝ → ℝ),
      (∀ ε : ℝ, 0 < ε → 0 < K ε ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < K ε * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε)) →
      (∀ (n p m : ℕ), Odd n → Nat.Perfect n → Nat.Prime p → Nat.Coprime p m → p % 4 = 1 →
        n = p * m ^ 2 → (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors.card = 3 →
        (∃ q₀ ∈ m.primeFactors,
          p ∣ ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) ∧ m.factorization q₀ = 1) →
        ((∏ r ∈ (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors, r : ℕ) : ℝ) <
          K (1 / (480 : ℝ)) ^ 317) ∧
      (∀ (n p m : ℕ), Odd n → Nat.Perfect n → Nat.Prime p → Nat.Coprime p m → p % 4 = 1 →
        n = p * m ^ 2 → (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors.card = 3 →
        (∃ q₀ ∈ m.primeFactors,
          p ∣ ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) ∧ m.factorization q₀ = 4) →
        ((∏ r ∈ (ArithmeticFunction.sigma 1 (m ^ 2) / p).primeFactors, r : ℕ) : ℝ) <
          max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33) ((max (K (1 / 96)) 1) ^ 169)) ∧
      (∃ B₁ : ℕ, ∀ n ∈ S₁, n < B₁) ∧ S₁.Finite ∧
      (∃ B₄ : ℕ, ∀ n ∈ S₄, n < B₄) ∧ S₄.Finite) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < K * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε)) →
      S₁.Finite ∧ S₄.Finite) := by
  sorry

/-- **Theorem 5:** Under effective `abc` with `K`, any odd perfect number
`n = p * m ^ 2` with `m < p` satisfies explicit bounds for all `0 < ε < 6 / 11`
and at `ε ∈ {2/11, 4/11, 1/2}`. Patrick Brown's unformalized 2016 preprint
(`arXiv:1602.01591`) proves `p < m` unconditionally (which would make `m < p`
empty); this Lean theorem gives a self-contained conditional bound without
invoking Brown's preprint. -/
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
      (n : ℝ) < K (2 / 11) ^ 12 ∧ (28561 : ℝ) < K (2 / 11) ∧
      (q : ℝ) ^ (2 * m.factorization q) < K (4 / 11) ^ 8 ∧ (n : ℝ) < K (4 / 11) ^ 24 ∧
      (q : ℝ) ^ (2 * m.factorization q) < K (1 / 2) ^ 32 ∧ (n : ℝ) < K (1 / 2) ^ 96 := by
  sorry

/-- **Theorem 6:** Under the conjectural rational multi-equation joint radical
bound (`hJ`, stronger than classical `abc`), for every `K_d : ℕ` there exist
five nonzero rational polynomial families and a uniform bound `B : ℕ` bounding
every odd perfect number `n = p ^ α * m ^ 2` with `ω(d) = k ≤ K_d` whose
canonical rational evaluation points avoid those five zero loci (in `mixPt`,
`q₀ ≥ 3` and `g ≥ 1` ensure `g * (q₀ - 1) - 1` never truncates in `ℕ`; Theorem 8
shows that nonzero polynomial exclusions cannot be removed in black-box use). -/
theorem OddPerfectABC.bounded_omega_d_of_joint_radical
    (hJ : ∀ (k : ℕ) (η : ℝ), 0 < η →
      ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
        ∀ (a b c : Fin k → ℕ), (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
          (∀ i, Nat.Coprime (a i) (b i)) →
          MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
          (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
            C * ((∏ r ∈ (∏ i : Fin k, a i * b i * c i).primeFactors, r : ℕ) : ℝ))
    (K_d : ℕ) :
    ∃ (Poly_3A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_std : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_ext : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ) (B : ℕ),
      (∀ k, Poly_3A k ≠ 0) ∧ (∀ k, Poly_std k ≠ 0) ∧ (∀ k, Poly_ext k ≠ 0) ∧
      (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n p α m : ℕ), Odd n → Nat.Perfect n → Nat.Prime p → Nat.Coprime p m →
        p % 4 = 1 → α % 4 = 1 → n = p ^ α * m ^ 2 →
        let d := ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α
        ∀ (k : ℕ) (q : Fin k → ℕ), k ≤ K_d → Function.Injective q →
          Finset.image q Finset.univ = d.primeFactors →
          let stdPt : Fin k → ℚ :=
            fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))
          (5 ≤ α → MvPolynomial.aeval (Fin.cases ((1 : ℚ) / ((p : ℚ) ^ (α + 1))) stdPt)
            (Poly_3A k) ≠ 0) →
          (α = 1 → MvPolynomial.aeval stdPt (Poly_std k) ≠ 0) →
          (α = 1 → ∀ r ∈ m.primeFactors, r ∉ d.primeFactors →
            MvPolynomial.aeval (Fin.cases ((1 : ℚ) / ((r : ℚ) ^ (2 * m.factorization r + 1))) stdPt)
              (Poly_ext k) ≠ 0) →
          (α = 1 → ∀ i₀ : Fin k,
            p ∣ ArithmeticFunction.sigma 1 ((q i₀) ^ (2 * m.factorization (q i₀))) →
            let mixPt : Fin k → ℚ := fun i ↦ if i = i₀ then
              let q₀ := q i₀; let g := ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) / p
              ((g * (q₀ - 1) - 1 : ℕ) : ℚ) / ((g * (q₀ - 1) * (p + 1) : ℕ) : ℚ)
              else stdPt i
            MvPolynomial.aeval mixPt (Poly_B k) ≠ 0) →
          (α = 1 → ∀ i₀ : Fin k,
            p ∣ ArithmeticFunction.sigma 1 ((q i₀) ^ (2 * m.factorization (q i₀))) →
            ∀ r ∈ m.primeFactors, r ∉ d.primeFactors →
            q i₀ ∣ ArithmeticFunction.sigma 1 (r ^ (2 * m.factorization r)) →
            let mixPt : Fin k → ℚ := fun i ↦ if i = i₀ then
              let q₀ := q i₀; let g := ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) / p
              ((g * (q₀ - 1) - 1 : ℕ) : ℚ) / ((g * (q₀ - 1) * (p + 1) : ℕ) : ℚ)
              else stdPt i
            MvPolynomial.aeval (Fin.cases ((1 : ℚ) / ((r : ℚ) ^ (2 * m.factorization r + 1))) mixPt)
              (Poly_A k) ≠ 0) →
          n < B := by
  sorry

/-- **Theorem 7:** Under `hJ` (rational `JointRadicalBound`), there exist nonzero
polynomials `Poly r ∈ ℚ[X₀, ..., X_r]` and uniform bounds `B₅, B₈ : ℕ` bounding
every odd perfect number `n = p ^ 5 * m ^ 2` with `m < p ^ 5` (`n < B₅`) and
`m < p ^ 8` (`n < B₈`) whose Euler-preimage evaluation point avoids
`Poly |S_p| = 0` (arbitrary `ω(d)` and `ω(n)`). -/
theorem OddPerfectABC.lock_b_alpha_five_of_joint_radical
    (hJ : ∀ (k : ℕ) (η : ℝ), 0 < η →
      ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
        ∀ (a b c : Fin k → ℕ), (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
          (∀ i, Nat.Coprime (a i) (b i)) →
          MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
          (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
            C * ((∏ r ∈ (∏ i : Fin k, a i * b i * c i).primeFactors, r : ℕ) : ℝ)) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B₅ B₈ : ℕ),
      (∀ r, Poly r ≠ 0) ∧
      ∀ (n p m : ℕ), Odd n → Nat.Perfect n → Nat.Prime p → Nat.Coprime p m → p % 4 = 1 →
        n = p ^ 5 * m ^ 2 →
        let S_p : Finset ℕ := m.primeFactors.filter
          (fun q ↦ p ∣ ArithmeticFunction.sigma 1 (q ^ (2 * m.factorization q)))
        let emb := S_p.orderEmbOfFin rfl
        let pt : Fin (S_p.card + 1) → ℚ := Fin.cases ((1 : ℚ) / ((p : ℚ) ^ 6))
          (fun i ↦ (1 : ℚ) / ((emb i : ℚ) ^ (2 * m.factorization (emb i) + 1)))
        MvPolynomial.aeval pt (Poly S_p.card) ≠ 0 →
        (m < p ^ 5 → n < B₅) ∧ (m < p ^ 8 → n < B₈) := by
  sorry

/-- **Theorem 8:** (1) Unconditionally, for every `k ≥ 2`, no constant `C > 0`
satisfies the polynomial-free joint radical bound at `η = 1 / 4` over all
`k`-tuples of coprime positive triples `a i + b i = c i`. (2) Given any witness
of rational `JointRadicalBound`, for every `k : ℕ` and `η > 0` there exist a
valid nonzero `P_adv` and `C > 0` vanishing whenever any coordinate equals
`1 / 27` (vacuous for `k = 0`; nonempty union of `k` hyperplanes for `k ≥ 1`,
containing arithmetic points such as `1 / 27 = 1 / 3 ^ 3`). -/
theorem OddPerfectABC.joint_radical_bound_poly_obstruction :
    (∀ k : ℕ, 2 ≤ k →
      ¬ ∃ C : ℝ, 0 < C ∧
        ∀ (a b c : Fin k → ℕ), (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
          (∀ i, Nat.Coprime (a i) (b i)) →
          (∏ i : Fin k, (c i : ℝ)) ^ (1 - (1 : ℝ) / 4) ≤
            C * ((∏ r ∈ (∏ i : Fin k, a i * b i * c i).primeFactors, r : ℕ) : ℝ)) ∧
    ((∀ (k : ℕ) (η : ℝ), 0 < η →
        ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
          ∀ (a b c : Fin k → ℕ), (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
            (∀ i, Nat.Coprime (a i) (b i)) →
            MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
            (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
              C * ((∏ r ∈ (∏ i : Fin k, a i * b i * c i).primeFactors, r : ℕ) : ℝ)) →
      ∀ (k : ℕ) (η : ℝ), 0 < η →
        ∃ (P_adv : MvPolynomial (Fin k) ℚ) (C : ℝ), P_adv ≠ 0 ∧ 0 < C ∧
          (∀ (a b c : Fin k → ℕ), (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
            (∀ i, Nat.Coprime (a i) (b i)) →
            MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P_adv ≠ 0 →
            (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
              C * ((∏ r ∈ (∏ i : Fin k, a i * b i * c i).primeFactors, r : ℕ) : ℝ)) ∧
          (∀ x : Fin k → ℚ, (∃ i : Fin k, x i = 1 / 27) → MvPolynomial.aeval x P_adv = 0)) := by
  sorry
