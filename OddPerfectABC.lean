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
public import OddPerfectABC.Strategy.Proofs.LockBProductMiracleAndVoletA
public import OddPerfectABC.Strategy.Proofs.SmallEulerPowerBounds
public import OddPerfectABC.Strategy.Proofs.LockCOmegaTwoComplete
public import OddPerfectABC.Strategy.Proofs.LockCEoOneOmegaThreeB5Complete
public import OddPerfectABC.Strategy.Proofs.LockCOmegaThreeEoFourAllQ0Complete
public import OddPerfectABC.Strategy.Proofs.DrisNarrowBandTight
public import OddPerfectABC.Strategy.Proofs.LockCJointRadical
public import OddPerfectABC.Strategy.Proofs.LockCEoOneAllKComplete
public import OddPerfectABC.Strategy.Proofs.LockBAlphaFiveJointRadical

/-!
# Effective Finiteness of Restricted Odd Perfect Numbers Under the `abc` Conjecture
# and an Obstruction to Joint Radical Bounds

Root library module connecting the pruned conditional proof closure in
`OddPerfectABC/` (extracted from `p-gourseaud/perfect-number`) to the eight
pure-Mathlib statements advertised in `Challenge.lean` and re-exported in
`Solution.lean` for `lake comparator` verification.
-/

public section

namespace OddPerfectABC.Internal

open ArithmeticFunction

/-- Uniqueness of Euler's decomposition `n = p ^ α * m ^ 2` for an odd perfect
number, bridging pure-Mathlib Euler parameters `(p, α, m)` to the canonical
internal structure `Strategy.OddPerfectParams n`. -/
private theorem canonical_params_of_euler_decomp
    {n p α m : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : Nat.Prime p) (hcop : Nat.Coprime p m) (hα_odd : Odd α) (hn : n = p ^ α * m ^ 2) :
    ∃ P : Strategy.OddPerfectParams n,
      P.p = p ∧ P.α = α ∧ P.m = m ∧
      P.index = ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α ∧
      (α = 1 → 2 * P.s * P.v ^ 2 = p + 1) := by
  obtain ⟨P⟩ := Strategy.Proofs.canonical_decomposition n hodd hperf
  have hn_pos : 0 < n := hperf.2
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0] at hn
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hn
    omega
  have hPm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hfac1 : n.factorization p = α + 2 * m.factorization p := by
    conv_lhs => rw [hn]
    rw [Nat.factorization_mul (pow_ne_zero α hp.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      FunLike.coe_add, Pi.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hp.factorization_self, mul_one]
  have hfac2 : n.factorization p = P.α * P.p.factorization p + 2 * P.m.factorization p := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hPm_pos.ne'),
      FunLike.coe_add, Pi.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
  have hpeq : P.p = p := by
    by_contra hne
    have hzero : P.p.factorization p = 0 := by
      rw [P.hp_prime.factorization, Finsupp.single_eq_of_ne (Ne.symm hne)]
    rw [hzero, mul_zero, zero_add] at hfac2
    have heq : α + 2 * m.factorization p = 2 * P.m.factorization p := hfac1.symm.trans hfac2
    obtain ⟨k, hk⟩ := hα_odd
    omega
  have hm_fac : m.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
  have hPm_fac : P.m.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      hp.not_dvd_one ((hpeq ▸ P.hcop).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
  have hαeq : P.α = α := by
    rw [hpeq, hp.factorization_self, mul_one, hPm_fac, mul_zero, add_zero] at hfac2
    rw [hm_fac, mul_zero, add_zero] at hfac1
    exact hfac2.symm.trans hfac1
  have hPmeq : P.m = m := by
    have hmul : p ^ α * P.m ^ 2 = p ^ α * m ^ 2 := by
      have h1 := P.hn_eq
      rw [hpeq, hαeq] at h1
      exact h1.symm.trans hn
    have hsq : P.m ^ 2 = m ^ 2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos α) hmul
    nlinarith
  have hPidx : P.index = ArithmeticFunction.sigma 1 (m ^ 2) / p ^ α := by
    have hsig : ArithmeticFunction.sigma 1 (m ^ 2) = p ^ α * P.index := by
      have h1 := P.hsigma_m
      change ArithmeticFunction.sigma 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h1
      rw [hpeq, hαeq, hPmeq] at h1
      simpa only [Strategy.OddPerfectParams.index, mul_assoc] using h1
    rw [hsig, Nat.mul_div_cancel_left _ (pow_pos hp.pos α)]
  refine ⟨P, hpeq, hαeq, hPmeq, hPidx, fun hα1 ↦ ?_⟩
  have hsp := P.hsigma_p
  rw [hpeq, hαeq, hα1, ArithmeticFunction.sigma_one_apply_prime_pow hp] at hsp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hsp
  omega

/-- Auxiliary congruence lemma for evaluating `Poly S.card` on `orderEmbOfFin` when
two finsets and value functions coincide. -/
private theorem aeval_orderEmb_eq
    (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ)
    {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂)
    {f₁ f₂ : ℕ → ℚ} (hf : f₁ = f₂) {c₁ c₂ : ℚ} (hc : c₁ = c₂) :
    MvPolynomial.aeval (Fin.cases c₁ (fun i ↦ f₁ ((S₁.orderEmbOfFin rfl) i))) (Poly S₁.card) =
    MvPolynomial.aeval (Fin.cases c₂ (fun i ↦ f₂ ((S₂.orderEmbOfFin rfl) i))) (Poly S₂.card) := by
  subst hS; subst hf; subst hc; rfl

theorem lock_b_p_mod_three_eq_two_proof
    (K : ℝ → ℝ)
    (hABC : ∀ ε : ℝ, 0 < ε → 0 < K ε ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < K ε * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε))
    (n p α m : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : Nat.Prime p) (hcop : Nat.Coprime p m) (_hp4 : p % 4 = 1) (hα4 : α % 4 = 1)
    (hn : n = p ^ α * m ^ 2) (hm_lt : m < p ^ α) (hp32 : p % 3 = 2) :
    (17 ≤ α → (n : ℝ) < K (1 / 24) ^ 121) ∧
    (13 ≤ α → (n : ℝ) < K (1 / 48) ^ 113 ∧ (n : ℝ) < K (1 / 24) ^ 576) ∧
    (9 ≤ α → (n : ℝ) < K (1 / 96) ^ 1220) := by
  have hα_odd : Odd α := Nat.odd_iff.mpr (by omega)
  obtain ⟨P, hpeq, hαeq, hPmeq, _, _⟩ :=
    canonical_params_of_euler_decomp hodd hperf hp hcop hα_odd hn
  have hmain := Strategy.Proofs.lock_b_p_mod_three_eq_two_complete_elimination_abc
    K hABC hodd hperf P (by rwa [hpeq, hαeq, hPmeq]) (by rwa [hpeq])
  rw [hαeq] at hmain
  exact hmain

theorem bounded_radical_index_proof (R : ℕ) (S : Finset ℕ) :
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
  refine ⟨fun K hABC ↦ ?_, fun hABC ↦ ?_⟩
  · obtain ⟨B, hB⟩ := Strategy.Proofs.bounded_radical_index_odd_perfect_effective_bound K hABC R
    refine ⟨B, fun n p α m hodd hperf hp hcop _ hα4 hn hrad ↦ ?_⟩
    obtain ⟨P, _, _, _, hPidx, _⟩ :=
      canonical_params_of_euler_decomp hodd hperf hp hcop (Nat.odd_iff.mpr (by omega)) hn
    exact hB n hodd hperf P (by simpa only [Assumptions.radical, hPidx] using hrad)
  · obtain ⟨hfinR, hfinS⟩ :=
      (Strategy.Proofs.bounded_radical_index_and_primeFactors_finite_of_abc R S).2.1 hABC
    refine ⟨hfinR.subset ?_, hfinS.subset ?_⟩
    · rintro n ⟨hodd, hperf, p, α, m, hp, hcop, _, hα4, hn, hrad⟩
      obtain ⟨P, _, _, _, hPidx, _⟩ :=
        canonical_params_of_euler_decomp hodd hperf hp hcop (Nat.odd_iff.mpr (by omega)) hn
      exact ⟨hodd, hperf, P, by simpa only [Assumptions.radical, hPidx] using hrad⟩
    · rintro n ⟨hodd, hperf, p, α, m, hp, hcop, _, hα4, hn, hsub⟩
      obtain ⟨P, _, _, _, hPidx, _⟩ :=
        canonical_params_of_euler_decomp hodd hperf hp hcop (Nat.odd_iff.mpr (by omega)) hn
      exact ⟨hodd, hperf, P, by rwa [hPidx]⟩

theorem alpha_one_omega_two_finite_proof :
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
  intro S₂
  have hsub : S₂ ⊆ {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : Strategy.OddPerfectParams n,
      P.α = 1 ∧ Assumptions.omega P.index = 2} := by
    rintro n ⟨hodd, hperf, p, m, hp, hcop, _, hn, hω2⟩
    obtain ⟨P, _, hαeq, _, hPidx, _⟩ :=
      canonical_params_of_euler_decomp hodd hperf hp hcop (by decide : Odd 1) (by simpa using hn)
    refine ⟨hodd, hperf, P, hαeq, ?_⟩
    simpa only [Assumptions.omega, hPidx, pow_one] using hω2
  obtain ⟨heff, habc, _, _⟩ := Strategy.Proofs.alpha_one_omega_two_complete_finite_of_abc
  refine ⟨fun K hABC ↦ ?_, fun hABC ↦ (habc hABC).subset hsub⟩
  obtain ⟨⟨B, hB⟩, hfin⟩ := heff K hABC
  refine ⟨⟨B, fun n hn ↦ ?_⟩, hfin.subset hsub⟩
  obtain ⟨hodd, hperf, P, hα1, hω2⟩ := hsub hn
  exact hB n hodd hperf P hα1 hω2

theorem alpha_one_omega_three_e0_one_four_finite_proof :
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
  intro S₁ S₄
  have hsub1 : S₁ ⊆ {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : Strategy.OddPerfectParams n,
      P.α = 1 ∧ Assumptions.omega P.index = 3 ∧
      ∃ q₀ ∈ P.m.primeFactors,
        P.p ∣ ArithmeticFunction.sigma 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        P.m.factorization q₀ = 1} := by
    rintro n ⟨hodd, hperf, p, m, hp, hcop, _, hn, hω3, q₀, hq₀, hdvd, he1⟩
    obtain ⟨P, hpeq, hαeq, hPmeq, hPidx, _⟩ :=
      canonical_params_of_euler_decomp hodd hperf hp hcop (by decide : Odd 1) (by simpa using hn)
    refine ⟨hodd, hperf, P, hαeq, ?_, q₀, ?_, ?_, ?_⟩
    · simpa only [Assumptions.omega, hPidx, pow_one] using hω3
    · rwa [hPmeq]
    · rwa [hpeq, hPmeq]
    · rwa [hPmeq]
  have hsub4 : S₄ ⊆ {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : Strategy.OddPerfectParams n,
      P.α = 1 ∧ Assumptions.omega P.index = 3 ∧
      ∃ q₀ ∈ P.m.primeFactors,
        P.p ∣ ArithmeticFunction.sigma 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        P.m.factorization q₀ = 4} := by
    rintro n ⟨hodd, hperf, p, m, hp, hcop, _, hn, hω3, q₀, hq₀, hdvd, he4⟩
    obtain ⟨P, hpeq, hαeq, hPmeq, hPidx, _⟩ :=
      canonical_params_of_euler_decomp hodd hperf hp hcop (by decide : Odd 1) (by simpa using hn)
    refine ⟨hodd, hperf, P, hαeq, ?_, q₀, ?_, ?_, ?_⟩
    · simpa only [Assumptions.omega, hPidx, pow_one] using hω3
    · rwa [hPmeq]
    · rwa [hpeq, hPmeq]
    · rwa [hPmeq]
  obtain ⟨heff1, habc1, _, _⟩ :=
    Strategy.Proofs.alpha_one_omega_three_e0_one_complete_finite_of_abc
  obtain ⟨heff4, habc4, _, _⟩ :=
    Strategy.Proofs.alpha_one_omega_three_e0_four_all_q0_finite_of_abc
  refine ⟨fun K hABC ↦ ?_, fun hABC ↦ ⟨(habc1 hABC).subset hsub1, (habc4 hABC).subset hsub4⟩⟩
  obtain ⟨hrad1, ⟨B₁, hB₁⟩, hfin1⟩ := heff1 K hABC
  obtain ⟨hrad4, ⟨B₄, hB₄⟩, hfin4⟩ := heff4 K hABC
  refine ⟨?_, ?_, ⟨B₁, fun n hn ↦ hB₁ n (hsub1 hn)⟩, hfin1.subset hsub1,
    ⟨B₄, fun n hn ↦ hB₄ n (hsub4 hn)⟩, hfin4.subset hsub4⟩
  · intro n p m hodd hperf hp hcop hp4 hn hω3 ⟨q₀, hq₀, hdvd, he1⟩
    obtain ⟨P, hpeq, hαeq, hPmeq, hPidx, _⟩ :=
      canonical_params_of_euler_decomp hodd hperf hp hcop (by decide : Odd 1) (by simpa using hn)
    have hmem : n ∈ S₁ := ⟨hodd, hperf, p, m, hp, hcop, hp4, hn, hω3, q₀, hq₀, hdvd, he1⟩
    have hlt := hrad1 n (hsub1 hmem) P hαeq
      (by simpa only [Assumptions.omega, hPidx, pow_one] using hω3)
      ⟨q₀, by rwa [hPmeq], by rwa [hpeq, hPmeq], by rwa [hPmeq]⟩
    simpa only [Assumptions.radical, hPidx, pow_one] using hlt
  · intro n p m hodd hperf hp hcop hp4 hn hω3 ⟨q₀, hq₀, hdvd, he4⟩
    obtain ⟨P, hpeq, hαeq, hPmeq, hPidx, _⟩ :=
      canonical_params_of_euler_decomp hodd hperf hp hcop (by decide : Odd 1) (by simpa using hn)
    have hmem : n ∈ S₄ := ⟨hodd, hperf, p, m, hp, hcop, hp4, hn, hω3, q₀, hq₀, hdvd, he4⟩
    have hlt := hrad4 n (hsub4 hmem) P hαeq
      (by simpa only [Assumptions.omega, hPidx, pow_one] using hω3)
      ⟨q₀, by rwa [hPmeq], by rwa [hpeq, hPmeq], by rwa [hPmeq]⟩
    simpa only [Assumptions.radical, hPidx, pow_one] using hlt

theorem dris_narrow_band_abc_proof
    (K : ℝ → ℝ)
    (hABC : ∀ ε : ℝ, 0 < ε → 0 < K ε ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < K ε * ((∏ r ∈ (a * b * c).primeFactors, r : ℕ) : ℝ) ^ (1 + ε))
    (n p m : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : Nat.Prime p) (hcop : Nat.Coprime p m) (_hp4 : p % 4 = 1)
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
  obtain ⟨P, hpeq, hαeq, hPmeq, _, _⟩ :=
    canonical_params_of_euler_decomp hodd hperf hp hcop (by decide : Odd 1) (by simpa using hn)
  obtain ⟨q, hq_mem, _, hrest⟩ :=
    Strategy.Proofs.dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hαeq
      (by rwa [hpeq, hPmeq])
  rw [hPmeq] at hq_mem hrest
  exact ⟨q, hq_mem, hrest⟩

theorem bounded_omega_d_of_joint_radical_proof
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
  obtain ⟨Poly_3A, Poly_std, Poly_ext, Poly_B, Poly_A, B,
    h3A_ne, hstd_ne, hext_ne, hB_ne, hA_ne, hbound⟩ :=
    Strategy.Proofs.odd_perfect_bounded_omega_d_complete_of_joint_radical hJ K_d
  refine ⟨Poly_3A, Poly_std, Poly_ext, Poly_B, Poly_A, B,
    h3A_ne, hstd_ne, hext_ne, hB_ne, hA_ne, ?_⟩
  intro n p α m hodd hperf hp hcop _ hα4 hn d k q hk hq_inj hq_img stdPt
    h3A hstd hext hB hA
  obtain ⟨P, hpeq, hαeq, hPmeq, hPidx, h2sv2⟩ :=
    canonical_params_of_euler_decomp hodd hperf hp hcop (Nat.odd_iff.mpr (by omega)) hn
  have hstd_eq : Strategy.Proofs.stdDPoint P q = stdPt := by
    funext i
    simp only [Strategy.Proofs.stdDPoint, stdPt, hPmeq]
  have hmix_eq : ∀ (hα1 : α = 1) (i₀ : Fin k),
      Strategy.Proofs.mixedEq2EvalPoint P q i₀ = fun i ↦
        if i = i₀ then
          let q₀ := q i₀
          let g := ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) / p
          ((g * (q₀ - 1) - 1 : ℕ) : ℚ) / ((g * (q₀ - 1) * (p + 1) : ℕ) : ℚ)
        else
          stdPt i := by
    intro hα1 i₀
    have hsv := h2sv2 hα1
    funext i
    dsimp only [Strategy.Proofs.mixedEq2EvalPoint, Strategy.Proofs.eulerGeneratorCofactor, stdPt]
    split_ifs
    · rw [hpeq, hPmeq]
      have hden :
          2 * (ArithmeticFunction.sigma 1 (q i₀ ^ (2 * m.factorization (q i₀))) / p) *
            (q i₀ - 1) * P.s * P.v ^ 2 =
          (ArithmeticFunction.sigma 1 (q i₀ ^ (2 * m.factorization (q i₀))) / p) *
            (q i₀ - 1) * (p + 1) := by
        calc
          2 * (ArithmeticFunction.sigma 1 (q i₀ ^ (2 * m.factorization (q i₀))) / p) *
              (q i₀ - 1) * P.s * P.v ^ 2
            = (ArithmeticFunction.sigma 1 (q i₀ ^ (2 * m.factorization (q i₀))) / p) *
                (q i₀ - 1) * (2 * P.s * P.v ^ 2) := by ring
          _ = (ArithmeticFunction.sigma 1 (q i₀ ^ (2 * m.factorization (q i₀))) / p) *
                (q i₀ - 1) * (p + 1) := by rw [hsv]
      rw [hden]
    · rw [hPmeq]
  refine hbound n hodd hperf P k q hk hq_inj (by rwa [hPidx]) ?_ ?_ ?_ ?_ ?_
  · intro hα5
    rw [hpeq, hαeq, hstd_eq]
    exact h3A (hαeq ▸ hα5)
  · intro hα1
    rw [hstd_eq]
    exact hstd (hαeq ▸ hα1)
  · intro hα1 r hr_m hr_nd
    rw [hPmeq] at hr_m
    rw [hPidx] at hr_nd
    have hex_eq : Strategy.Proofs.stdDExtraPoint P q r =
        Fin.cases ((1 : ℚ) / ((r : ℚ) ^ (2 * m.factorization r + 1))) stdPt := by
      unfold Strategy.Proofs.stdDExtraPoint
      rw [hPmeq, hstd_eq]
    rw [hex_eq]
    exact hext (hαeq ▸ hα1) r hr_m hr_nd
  · intro hα1 i₀ hp_dvd
    have hα1' : α = 1 := hαeq ▸ hα1
    rw [hpeq, hPmeq] at hp_dvd
    rw [hmix_eq hα1' i₀]
    exact hB hα1' i₀ hp_dvd
  · intro hα1 i₀ hp_dvd r hr_m hr_nd hqi_dvd
    have hα1' : α = 1 := hαeq ▸ hα1
    rw [hpeq, hPmeq] at hp_dvd
    rw [hPmeq] at hr_m hqi_dvd
    rw [hPidx] at hr_nd
    have hex_eq : Strategy.Proofs.mixedEq2ExtraEvalPoint P q i₀ r =
        Fin.cases ((1 : ℚ) / ((r : ℚ) ^ (2 * m.factorization r + 1)))
          (fun i ↦
            if i = i₀ then
              let q₀ := q i₀
              let g := ArithmeticFunction.sigma 1 (q₀ ^ (2 * m.factorization q₀)) / p
              ((g * (q₀ - 1) - 1 : ℕ) : ℚ) / ((g * (q₀ - 1) * (p + 1) : ℕ) : ℚ)
            else
              stdPt i) := by
      unfold Strategy.Proofs.mixedEq2ExtraEvalPoint
      rw [hPmeq, hmix_eq hα1' i₀]
    rw [hex_eq]
    exact hA hα1' i₀ hp_dvd r hr_m hr_nd hqi_dvd

theorem lock_b_alpha_five_of_joint_radical_proof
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
  obtain ⟨Poly, B₅, B₈, hPoly_ne, hbound⟩ :=
    Strategy.Proofs.lock_b_alpha_five_joint_radical_complete hJ
  refine ⟨Poly, B₅, B₈, hPoly_ne, ?_⟩
  intro n p m hodd hperf hp hcop _ hn S_p emb pt hne
  obtain ⟨P, hpeq, hαeq, hPmeq, _, _⟩ :=
    canonical_params_of_euler_decomp hodd hperf hp hcop (by decide : Odd 5) hn
  have hS_eq : Strategy.Proofs.eulerPreimages P = S_p := by
    simp only [Strategy.Proofs.eulerPreimages, S_p, hpeq, hPmeq]
  have hf_eq : (fun x : ℕ ↦ (1 : ℚ) / ((x : ℚ) ^ (2 * P.m.factorization x + 1))) =
      (fun x : ℕ ↦ (1 : ℚ) / ((x : ℚ) ^ (2 * m.factorization x + 1))) := by
    funext x; rw [hPmeq]
  have hc_eq : (1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)) = (1 : ℚ) / ((p : ℚ) ^ 6) := by
    rw [hpeq, hαeq]
  have haeval_eq := aeval_orderEmb_eq Poly hS_eq hf_eq hc_eq
  have hPne : MvPolynomial.aeval (Strategy.Proofs.eulerPreimagesPoint P)
      (Poly (Strategy.Proofs.eulerPreimages P).card) ≠ 0 := by
    change MvPolynomial.aeval
        (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
          (fun i ↦ (1 : ℚ) / ((((Strategy.Proofs.eulerPreimages P).orderEmbOfFin rfl) i : ℚ) ^
            (2 * P.m.factorization (((Strategy.Proofs.eulerPreimages P).orderEmbOfFin rfl) i) + 1))))
        (Poly (Strategy.Proofs.eulerPreimages P).card) ≠ 0
    rw [haeval_eq]
    exact hne
  have hres := hbound n hodd hperf P hαeq hPne
  rw [hpeq, hPmeq] at hres
  exact hres

theorem joint_radical_bound_poly_obstruction_proof :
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
  ⟨fun k hk ↦ Strategy.Proofs.jointRadicalBound_requires_poly_for_k_ge_two k hk,
   fun hJ k _ hη ↦ Strategy.Proofs.jointRadicalBound_blackbox_adversarial_vanishing hJ k hη⟩

end OddPerfectABC.Internal
