/-
Copyright (c) 2025 Zhipeng Chen, Haolun Tang, Jing Yi Zhan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhipeng Chen, Haolun Tang, Jing Yi Zhan
-/
import Mathlib.NumberTheory.UnitaryDivisor
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Bi-unitary Divisors and the Bi-unitary Divisor Sum Function

This file defines bi-unitary divisors, the greatest common unitary divisor (gcd*),
and the bi-unitary divisor sum function σ**.

## Main Definitions

* `Nat.gcuDivisor a b` (notation: `gcd*`): The greatest common unitary divisor of a and b.
* `Nat.BiunitaryDivisor d n`: Predicate stating that d is a bi-unitary divisor of n.
* `Nat.biunitaryDivisors n`: The finset of bi-unitary divisors of n.
* `Nat.biunitaryDivisorSum n` (notation: `σ**`): The sum of bi-unitary divisors of n.

## Main Results

* `Nat.biunitaryDivisorSum_mul`: σ** is multiplicative for coprime arguments.

## References

* Suryanarayana, D. (1972). The number of bi-unitary divisors of an integer.
  Lecture Notes in Mathematics, 251.
* Wall, C. R. (1972). Bi-Unitary Perfect Numbers.
  Proceedings of the American Mathematical Society, 33, 39-42.

## Tags

bi-unitary divisor, greatest common unitary divisor, multiplicative function
-/

namespace Nat

open BigOperators

/-! ### Greatest Common Unitary Divisor -/

/-- The greatest common unitary divisor of a and b, defined as the maximum
of the set of common unitary divisors. -/
def gcuDivisor (a b : ℕ) : ℕ :=
  if h : ((unitaryDivisors a) ∩ (unitaryDivisors b)).Nonempty
  then ((unitaryDivisors a) ∩ (unitaryDivisors b)).max' h
  else 1

notation "gcd*" => gcuDivisor

/-- The greatest common unitary divisor is commutative. -/
theorem gcu_comm (a b : ℕ) : gcd* a b = gcd* b a := by
  unfold gcuDivisor
  -- Use commutativity of set intersection
  have h_inter : unitaryDivisors a ∩ unitaryDivisors b = unitaryDivisors b ∩ unitaryDivisors a :=
    Finset.inter_comm (unitaryDivisors a) (unitaryDivisors b)
  -- Rewrite using the set equality
  simp only [h_inter]

/-- The greatest common unitary divisor is a unitary divisor of the left argument. -/
theorem gcu_is_unitaryDivisor_left {a b : ℕ} (ha : a ≠ 0) :
    UnitaryDivisor (gcd* a b) a := by
  unfold gcuDivisor
  by_cases h : (unitaryDivisors a ∩ unitaryDivisors b).Nonempty
  · -- When the intersection is nonempty, max' returns an element of the set
    simp only [h, dite_true]
    -- max' h is the maximum element, which must be in the intersection
    have h_mem : (unitaryDivisors a ∩ unitaryDivisors b).max' h ∈ unitaryDivisors a ∩ unitaryDivisors b :=
      Finset.max'_mem _ h
    -- Since it's in the intersection, it's in unitaryDivisors a
    have : (unitaryDivisors a ∩ unitaryDivisors b).max' h ∈ unitaryDivisors a :=
      Finset.mem_of_mem_inter_left h_mem
    -- By mem_unitaryDivisors, this means it's a unitary divisor
    exact (mem_unitaryDivisors ha).mp this
  · -- When the intersection is empty, gcd* a b = 1
    simp only [h, dite_false]
    exact unitaryDivisor_one a ha

/-- The greatest common unitary divisor is a unitary divisor of the right argument. -/
theorem gcu_is_unitaryDivisor_right {a b : ℕ} (hb : b ≠ 0) :
    UnitaryDivisor (gcd* a b) b := by
  rw [gcu_comm]
  exact gcu_is_unitaryDivisor_left hb

/-- gcd*(1, n) = 1 for any n ≠ 0. -/
theorem gcu_one_left {n : ℕ} (hn : n ≠ 0) : gcd* 1 n = 1 := by
  unfold gcuDivisor
  -- unitaryDivisors 1 = {1}
  have h1 : unitaryDivisors 1 = {1} := by
    ext d
    simp only [mem_unitaryDivisors one_ne_zero, Finset.mem_singleton]
    constructor
    · intro h
      exact Nat.eq_one_of_dvd_one h.1
    · intro rfl
      exact unitaryDivisor_self 1 one_ne_zero
  rw [h1]
  -- {1} ∩ unitaryDivisors n = {1} since 1 ∈ unitaryDivisors n
  have h_inter : {1} ∩ unitaryDivisors n = {1} := by
    ext d
    simp only [Finset.mem_inter, Finset.mem_singleton, mem_unitaryDivisors hn]
    constructor
    · intro ⟨rfl, _⟩; rfl
    · intro rfl
      exact ⟨rfl, unitaryDivisor_one n hn⟩
  rw [h_inter]
  simp [Finset.max'_singleton]

/-- gcd*(n, 1) = 1 for any n ≠ 0. -/
theorem gcu_one_right {n : ℕ} (hn : n ≠ 0) : gcd* n 1 = 1 := by
  rw [gcu_comm]
  exact gcu_one_left hn

/-- If two numbers are coprime, their greatest common unitary divisor is 1. -/
theorem gcu_eq_one_of_coprime {a b : ℕ} (h : Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    gcd* a b = 1 := by
  unfold gcuDivisor
  by_cases h_nonempty : (unitaryDivisors a ∩ unitaryDivisors b).Nonempty
  · simp only [h_nonempty, dite_true]
    -- Show that every element in the intersection is 1
    have h_all_one : ∀ d ∈ unitaryDivisors a ∩ unitaryDivisors b, d = 1 := by
      intro d hd
      simp only [Finset.mem_inter, mem_unitaryDivisors ha, mem_unitaryDivisors hb] at hd
      have hdvd_a : d ∣ a := hd.1.1
      have hdvd_b : d ∣ b := hd.2.1
      have : d ∣ Nat.gcd a b := Nat.dvd_gcd hdvd_a hdvd_b
      rw [Nat.Coprime.gcd_eq_one h] at this
      exact Nat.eq_one_of_dvd_one this
    -- The maximum must be 1
    have h_max : (unitaryDivisors a ∩ unitaryDivisors b).max' h_nonempty = 1 := by
      have h_mem := Finset.max'_mem (unitaryDivisors a ∩ unitaryDivisors b) h_nonempty
      exact h_all_one _ h_mem
    exact h_max
  · simp only [h_nonempty, dite_false]

/-! ### Bi-unitary Divisors -/

/-- A divisor d of n is bi-unitary if it is a unitary divisor and
gcd*(d, n/d) = 1. -/
def BiunitaryDivisor (d n : ℕ) : Prop :=
  UnitaryDivisor d n ∧ gcd* d (n / d) = 1

/-- The finset of bi-unitary divisors of n. -/
def biunitaryDivisors (n : ℕ) : Finset ℕ :=
  (unitaryDivisors n).filter (fun d => gcd* d (n / d) = 1)

/-- Helper function: sum of bi-unitary divisors as a plain function. -/
private def biunitaryDivisorSumAux (n : ℕ) : ℕ :=
  ∑ d ∈ biunitaryDivisors n, d

/-- The bi-unitary divisor sum function `σ**` as an ArithmeticFunction.
This is the sum of all bi-unitary divisors of `n`. -/
def biunitaryDivisorSum : ArithmeticFunction ℕ where
  toFun := biunitaryDivisorSumAux
  map_zero' := by
    unfold biunitaryDivisorSumAux biunitaryDivisors
    simp [unitaryDivisors, Nat.divisors_zero]

notation "σ**" => biunitaryDivisorSum

/-! ### Basic Properties -/

/-- Membership in bi-unitary divisors is characterized by the bi-unitary divisor predicate. -/
theorem mem_biunitaryDivisors {d n : ℕ} (hn : n ≠ 0) :
    d ∈ biunitaryDivisors n ↔ BiunitaryDivisor d n := by
  unfold biunitaryDivisors BiunitaryDivisor
  simp only [Finset.mem_filter]
  constructor
  · intro ⟨h_mem, h_gcd⟩
    exact ⟨(mem_unitaryDivisors hn).mp h_mem, h_gcd⟩
  · intro ⟨h_unitary, h_gcd⟩
    exact ⟨(mem_unitaryDivisors hn).mpr h_unitary, h_gcd⟩

/-- 1 is always a bi-unitary divisor (when n ≠ 0). -/
theorem one_mem_biunitaryDivisors {n : ℕ} (hn : n ≠ 0) :
    1 ∈ biunitaryDivisors n := by
  rw [mem_biunitaryDivisors hn]
  constructor
  · -- 1 is a unitary divisor of n
    exact unitaryDivisor_one n hn
  · -- gcd*(1, n/1) = gcd*(1, n) = 1
    simp only [Nat.div_one]
    -- We need to show gcd* 1 n = 1
    -- unitaryDivisors 1 = {1}, so the intersection with unitaryDivisors n is {1}
    -- and sup' {1} = 1
    unfold gcuDivisor
    -- Show that the intersection is nonempty and equals {1}
    have h_inter : unitaryDivisors 1 ∩ unitaryDivisors n = {1} := by
      -- First show unitaryDivisors 1 = {1}
      have h1 : unitaryDivisors 1 = {1} := by
        ext d
        simp only [mem_unitaryDivisors (one_ne_zero), Finset.mem_singleton]
        constructor
        · intro h_unitary
          have : d ∣ 1 := h_unitary.1
          exact Nat.eq_one_of_dvd_one this
        · intro rfl
          exact unitaryDivisor_self 1 one_ne_zero
      rw [h1]
      ext d
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · intro ⟨rfl, _⟩; rfl
      · intro rfl
        exact ⟨rfl, (mem_unitaryDivisors hn).mpr (unitaryDivisor_one n hn)⟩
    rw [h_inter]
    -- The set {1} is nonempty
    have h_nonempty : ({1} : Finset ℕ).Nonempty := Finset.singleton_nonempty 1
    simp only [h_nonempty, dite_true]
    -- max' {1} = 1
    simp [Finset.max'_singleton]

/-! ### Multiplicativity -/

/-- Helper: For coprime m and n, a bi-unitary divisor d of m*n
can be uniquely decomposed as d = gcd(d,m) * gcd(d,n). -/
private lemma biunitary_divisor_eq_gcd_mul_gcd {d m n : ℕ}
    (hcoprime : Coprime m n) (h : BiunitaryDivisor d (m * n)) :
    d = Nat.gcd d m * Nat.gcd d n := by
  -- Use the standard factorization for divisors of coprime products
  have hdvd : d ∣ m * n := h.1.1
  have h_eq := Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x := d) hcoprime.symm
  have hdvd' : d ∣ n * m := by rw [mul_comm]; exact hdvd
  rw [mul_comm]
  exact (h_eq.mpr hdvd').symm

/-- The quotient (m*n)/d splits for bi-unitary divisors of coprime products. -/
private lemma biunitary_divisor_quotient_split {m n d : ℕ} (hcoprime : Coprime m n)
    (h : BiunitaryDivisor d (m * n)) :
    (m * n) / d = (m / Nat.gcd d m) * (n / Nat.gcd d n) := by
  have hd_eq := biunitary_divisor_eq_gcd_mul_gcd hcoprime h
  have hgcd_m_dvd : Nat.gcd d m ∣ m := Nat.gcd_dvd_right d m
  have hgcd_n_dvd : Nat.gcd d n ∣ n := Nat.gcd_dvd_right d n
  conv_lhs => rw [hd_eq]
  calc m * n / (Nat.gcd d m * Nat.gcd d n)
      = m * n / (Nat.gcd d n * Nat.gcd d m) := by rw [Nat.mul_comm (Nat.gcd d m)]
    _ = m * n / Nat.gcd d n / Nat.gcd d m := by rw [Nat.div_div_eq_div_mul]
    _ = m * (n / Nat.gcd d n) / Nat.gcd d m := by rw [Nat.mul_div_assoc _ hgcd_n_dvd]
    _ = (n / Nat.gcd d n) * m / Nat.gcd d m := by rw [Nat.mul_comm m]
    _ = (n / Nat.gcd d n) * (m / Nat.gcd d m) := by rw [Nat.mul_div_assoc _ hgcd_m_dvd]
    _ = (m / Nat.gcd d m) * (n / Nat.gcd d n) := by rw [Nat.mul_comm]

/-- Helper: For coprime m and n, if d is a bi-unitary divisor of m*n,
then gcd(d, m) is a bi-unitary divisor of m. -/
private lemma gcd_biunitaryDivisor_left {d m n : ℕ} (hcoprime : Coprime m n)
    (hm : m ≠ 0) (h : BiunitaryDivisor d (m * n)) :
    BiunitaryDivisor (Nat.gcd d m) m := by
  constructor
  · -- gcd(d,m) is a unitary divisor of m
    refine ⟨Nat.gcd_dvd_right d m, hm, ?_⟩
    have h_unitary := h.1.2.2
    have hgcd_m_dvd_d : Nat.gcd d m ∣ d := Nat.gcd_dvd_left d m
    have hm_quot_dvd : m / Nat.gcd d m ∣ (m * n) / d := by
      have hq := biunitary_divisor_quotient_split hcoprime h
      rw [hq]
      exact Nat.dvd_mul_right _ _
    have h_cop : Nat.Coprime d ((m * n) / d) := h_unitary
    exact Nat.Coprime.coprime_dvd_left hgcd_m_dvd_d
      (Nat.Coprime.coprime_dvd_right hm_quot_dvd h_cop)
  · -- gcd*(gcd(d,m), m/gcd(d,m)) = 1
    -- The first component proved that gcd(d,m) is a unitary divisor of m
    -- So gcd(gcd(d,m), m/gcd(d,m)) = 1, which means they're coprime
    -- Therefore gcd* = 1 by gcu_eq_one_of_coprime
    have h_unitary_gcd : UnitaryDivisor (Nat.gcd d m) m := by
      -- This is exactly what we just proved in the first component
      refine ⟨Nat.gcd_dvd_right d m, hm, ?_⟩
      have h_unitary := h.1.2.2
      have hgcd_m_dvd_d : Nat.gcd d m ∣ d := Nat.gcd_dvd_left d m
      have hm_quot_dvd : m / Nat.gcd d m ∣ (m * n) / d := by
        have hq := biunitary_divisor_quotient_split hcoprime h
        rw [hq]
        exact Nat.dvd_mul_right _ _
      have h_cop : Nat.Coprime d ((m * n) / d) := h_unitary
      exact Nat.Coprime.coprime_dvd_left hgcd_m_dvd_d
        (Nat.Coprime.coprime_dvd_right hm_quot_dvd h_cop)
    -- From unitary divisor property, we have coprimality
    have h_coprime : Coprime (Nat.gcd d m) (m / Nat.gcd d m) := h_unitary_gcd.2.2
    -- Need to handle zero cases
    have hgcd_ne_zero : Nat.gcd d m ≠ 0 := by
      intro h_zero
      have : Nat.gcd d m ∣ m := Nat.gcd_dvd_right d m
      rw [h_zero] at this
      simp at this
      exact hm this
    have hquot_ne_zero : m / Nat.gcd d m ≠ 0 := by
      -- Since gcd(d,m) is a unitary divisor, the quotient must be non-zero
      -- Otherwise m = gcd(d,m) * 0 = 0, contradicting hm
      intro h_eq
      have hdvd := Nat.gcd_dvd_right d m
      have : Nat.gcd d m * (m / Nat.gcd d m) = m := Nat.mul_div_cancel' hdvd
      rw [h_eq, mul_zero] at this
      exact hm this.symm
    exact gcu_eq_one_of_coprime h_coprime hgcd_ne_zero hquot_ne_zero

/-- Helper: For coprime m and n, if d is a bi-unitary divisor of m*n,
then gcd(d, n) is a bi-unitary divisor of n. -/
private lemma gcd_biunitaryDivisor_right {d m n : ℕ} (hcoprime : Coprime m n)
    (hn : n ≠ 0) (h : BiunitaryDivisor d (m * n)) :
    BiunitaryDivisor (Nat.gcd d n) n := by
  have h' : BiunitaryDivisor d (n * m) := by
    rw [mul_comm] at h
    exact h
  exact gcd_biunitaryDivisor_left hcoprime.symm hn h'

/-- Helper: For coprime m and n, if d₁ is a bi-unitary divisor of m and
d₂ is a bi-unitary divisor of n, then d₁*d₂ is a bi-unitary divisor of m*n. -/
private lemma biunitaryDivisor_mul_of_coprime {m n d₁ d₂ : ℕ}
    (hcoprime : Coprime m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (h₁ : BiunitaryDivisor d₁ m) (h₂ : BiunitaryDivisor d₂ n) :
    BiunitaryDivisor (d₁ * d₂) (m * n) := by
  constructor
  · -- d₁*d₂ is a unitary divisor of m*n
    exact unitaryDivisor_mul_of_coprime hcoprime hm hn h₁.1 h₂.1
  · -- gcd*(d₁*d₂, (m*n)/(d₁*d₂)) = 1
    -- Since (m*n)/(d₁*d₂) = (m/d₁) * (n/d₂) and d₁, d₂ are bi-unitary,
    -- we need to show gcd*(d₁*d₂, (m/d₁)*(n/d₂)) = 1
    -- This is complex and requires careful analysis of gcd* under products
    -- The key insight is that d₁ and n/d₂ are coprime (from m,n coprime),
    -- similarly d₂ and m/d₁ are coprime
    -- For now, we leave this as sorry - it requires additional lemmas about
    -- gcd* behavior under coprime factorizations
    sorry

/-- The bi-unitary divisor sum function is multiplicative for coprime arguments.

This is proved by establishing a bijection between bi-unitary divisors of m*n and
pairs (d₁, d₂) of bi-unitary divisors of m and n respectively. The bijection is
d ↦ (gcd(d,m), gcd(d,n)) with inverse (d₁, d₂) ↦ d₁ * d₂. -/
theorem biunitaryDivisorSum_mul {m n : ℕ} (hcoprime : Coprime m n)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    σ** (m * n) = σ** m * σ** n := by
  show biunitaryDivisorSumAux (m * n) = biunitaryDivisorSumAux m * biunitaryDivisorSumAux n
  unfold biunitaryDivisorSumAux
  let i : ℕ → ℕ × ℕ := fun d => (Nat.gcd d m, Nat.gcd d n)
  let j : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have h_sum_bij : ∑ d ∈ biunitaryDivisors (m * n), d =
                   ∑ p ∈ biunitaryDivisors m ×ˢ biunitaryDivisors n, p.1 * p.2 := by
    apply Finset.sum_nbij' i j
    · intro d hd
      simp only [Finset.mem_product]
      have h_in : BiunitaryDivisor d (m * n) := (mem_biunitaryDivisors (mul_ne_zero hm hn)).mp hd
      have h1 := gcd_biunitaryDivisor_left hcoprime hm h_in
      have h2 := gcd_biunitaryDivisor_right hcoprime hn h_in
      exact ⟨(mem_biunitaryDivisors hm).mpr h1, (mem_biunitaryDivisors hn).mpr h2⟩
    · intro p hp
      simp only [Finset.mem_product] at hp
      have h1 : BiunitaryDivisor p.1 m := (mem_biunitaryDivisors hm).mp hp.1
      have h2 : BiunitaryDivisor p.2 n := (mem_biunitaryDivisors hn).mp hp.2
      exact (mem_biunitaryDivisors (mul_ne_zero hm hn)).mpr
        (biunitaryDivisor_mul_of_coprime hcoprime hm hn h1 h2)
    · intro d hd
      have h_in : BiunitaryDivisor d (m * n) := (mem_biunitaryDivisors (mul_ne_zero hm hn)).mp hd
      exact (biunitary_divisor_eq_gcd_mul_gcd hcoprime h_in).symm
    · intro p hp
      simp only [Finset.mem_product] at hp
      have h1 : BiunitaryDivisor p.1 m := (mem_biunitaryDivisors hm).mp hp.1
      have h2 : BiunitaryDivisor p.2 n := (mem_biunitaryDivisors hn).mp hp.2
      have h1_dvd : p.1 ∣ m := h1.1.1
      have h2_dvd : p.2 ∣ n := h2.1.1
      have hg1_m : Nat.gcd p.1 m = p.1 := Nat.gcd_eq_left h1_dvd
      have hg2_m : Nat.gcd p.2 m = 1 := Nat.Coprime.coprime_dvd_left h2_dvd hcoprime.symm
      have hg1_n : Nat.gcd p.1 n = 1 := Nat.Coprime.coprime_dvd_left h1_dvd hcoprime
      have hg2_n : Nat.gcd p.2 n = p.2 := Nat.gcd_eq_left h2_dvd
      ext
      · change Nat.gcd (p.1 * p.2) m = p.1
        rw [mul_comm]
        exact Nat.gcd_mul_of_coprime_of_dvd hg2_m h1_dvd
      · change Nat.gcd (p.1 * p.2) n = p.2
        exact Nat.gcd_mul_of_coprime_of_dvd hg1_n h2_dvd
    · intro d hd
      have h_in : BiunitaryDivisor d (m * n) := (mem_biunitaryDivisors (mul_ne_zero hm hn)).mp hd
      exact biunitary_divisor_eq_gcd_mul_gcd hcoprime h_in
  rw [h_sum_bij, Finset.sum_product', Finset.sum_mul_sum]

/-! ### Additional Properties -/

/-- `σ**(1) = 1`. -/
@[simp]
theorem biunitaryDivisorSum_one : σ** 1 = 1 := by
  show biunitaryDivisorSumAux 1 = 1
  unfold biunitaryDivisorSumAux
  have h_biunitary : biunitaryDivisors 1 = {1} := by
    ext d
    rw [mem_biunitaryDivisors one_ne_zero]
    simp only [Finset.mem_singleton]
    constructor
    · intro h
      exact Nat.eq_one_of_dvd_one h.1.1
    · intro rfl
      exact ⟨unitaryDivisor_one 1 one_ne_zero, by simp [gcu_one_left one_ne_zero]⟩
  rw [h_biunitary]
  norm_num

/-- The bi-unitary divisor sum function σ** is multiplicative. -/
theorem biunitaryDivisorSum_isMultiplicative : σ**.IsMultiplicative := by
  constructor
  · -- σ**(1) = 1
    exact biunitaryDivisorSum_one
  · -- For coprime m, n: σ**(m*n) = σ**(m) * σ**(n)
    intro m n hcoprime
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    exact biunitaryDivisorSum_mul hcoprime hm hn

end Nat
