module

public import OddPerfectABC

public section

/-!
# Proved Solution — Effective Finiteness of Restricted Odd Perfect Numbers
# Under the `abc` Conjecture and an Obstruction to Joint Radical Bounds

Connects the eight pure-Mathlib statements in `Challenge.lean` to their
completed proofs in `OddPerfectABC`. `lake comparator` checks that each
declaration below matches `Challenge.lean` identically and uses only the
permitted standard axioms `[propext, Quot.sound, Classical.choice]`.
-/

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
    (9 ≤ α → (n : ℝ) < K (1 / 96) ^ 1220) :=
  OddPerfectABC.Internal.lock_b_p_mod_three_eq_two_proof
    K hABC n p α m hodd hperf hp hcop hp4 hα4 hn hm_lt hp32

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
        (ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α).primeFactors ⊆ S}.Finite) :=
  OddPerfectABC.Internal.bounded_radical_index_proof R S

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
      S₂.Finite) :=
  OddPerfectABC.Internal.alpha_one_omega_two_finite_proof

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
      S₁.Finite ∧ S₄.Finite) :=
  OddPerfectABC.Internal.alpha_one_omega_three_e0_one_four_finite_proof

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
      (n : ℝ) < K (1 / 2) ^ 96 :=
  OddPerfectABC.Internal.dris_narrow_band_abc_proof
    K hABC n p m hodd hperf hp hcop hp4 hn hm_lt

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
          n < B :=
  OddPerfectABC.Internal.bounded_omega_d_of_joint_radical_proof hJ K_d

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
        (m < p ^ 5 → n < B₅) ∧ (m < p ^ 8 → n < B₈) :=
  OddPerfectABC.Internal.lock_b_alpha_five_of_joint_radical_proof hJ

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
            MvPolynomial.aeval x P_adv = 0)) :=
  OddPerfectABC.Internal.joint_radical_bound_poly_obstruction_proof
