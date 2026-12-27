/-
Copyright 2026 洪浩淼 (Hong Haomiao) / Formalized by Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 368 — Pólya's Theorem ($P^+(n(n+1)) \to \infty$)

Formalized by **Gemini Neon** under the direction of 洪浩淼 (Hong Haomiao, `@dumbjack`),
adapting the target statement from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/368.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Proof overview (Størmer 1897 / Pólya 1918)

To show `F n = (n * (n + 1)).maxPrimeFac → ∞`, it suffices to show that for every bound `B ≥ 2`,
only finitely many `n ≥ 1` have all prime factors of `n * (n + 1)` at most `B`.

1. Writing `x = 2n + 1` and factoring `4n(n + 1) = d * y^2` with `d` squarefree gives a Pell
   equation `x^2 = d * y^2 + 1` with `d ≥ 2` chosen from the finite set of `B`-smooth squarefree
   integers and `y` being `B`-smooth.
2. For each fixed `d ≥ 2`, if any positive solution exists, all positive solutions `(x, y)` are
   powers `(X_k, Y_k)` of the minimal positive solution `(x₁, y₁)` in `ℤ[√d]`.
3. For any prime `q` and any positive solution `(X, Y)` with `(X', Y') = (X + Y√d)^q`:
   - `Y ∣ Y'` and `Y'` has strictly more distinct prime factors than `Y`.
   - If `Y'` is `B`-smooth, then `q ≤ 2B`: for `q = 2` this is immediate; for odd `q`, either
     `q ∣ Y'` (so `q ≤ B`), or `Y'/Y` has an odd prime divisor `p ≠ q` not dividing `Y` (so
     `p ≤ B`), and the element `g^2` in the norm-1 conic `a^2 - d b^2 = 1` over `ℤ/pℤ` (which
     has at most `2p` points) has exact order `q`, forcing `q ≤ 2p ≤ 2B`.
4. Consequently, any `k ≥ 1` with `Y_k` `B`-smooth has at most `B + 1` prime factors (counted
   with multiplicity), each at most `2B`, so `k ≤ (2B)^(B + 1)`. Hence only finitely many
   `B`-smooth pairs `(n, n + 1)` exist.
-/

@[expose] public section

namespace Erdos368

open Filter

/-- The largest prime factor of $n(n+1)$. -/
def F (n : ℕ) : ℕ := (n * (n + 1)).maxPrimeFac

section Helpers

private def IsSmooth (B n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B

private lemma isSmooth_of_dvd {B a b : ℕ} (hb : IsSmooth B b) (hab : a ∣ b) : IsSmooth B a :=
  fun p hp hpa => hb p hp (hpa.trans hab)

private lemma primeFactors_card_le_of_isSmooth {B n : ℕ} (hn : IsSmooth B n) :
    n.primeFactors.card ≤ B + 1 := by
  have hsub : n.primeFactors ⊆ Finset.range (B + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have ⟨hp_prime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have := hn p hp_prime hpdvd
    omega
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Factor any nonzero natural number `m` as `d * y^2` where `d` is squarefree and `d ∣ m`, `y ∣ m`. -/
private lemma exists_squarefree_mul_sq {m : ℕ} (hm : m ≠ 0) :
    ∃ d y : ℕ, Squarefree d ∧ m = d * y ^ 2 ∧ d ∣ m ∧ y ∣ m := by
  set d := ∏ p ∈ m.factorization.support with Odd (m.factorization p), p
  set y := ∏ p ∈ m.factorization.support, p ^ (m.factorization p / 2)
  have hprod : ∏ p ∈ m.factorization.support, p ^ m.factorization p = m := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hm
  have hmeq : m = d * y ^ 2 := by
    rw [← hprod]
    have hy2 : y ^ 2 = ∏ p ∈ m.factorization.support, p ^ (2 * (m.factorization p / 2)) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hy2]
    have hd : d = ∏ p ∈ m.factorization.support, p ^ (m.factorization p % 2) := by
      unfold d
      rw [← Finset.prod_filter_mul_prod_filter_not m.factorization.support
        (fun p => Odd (m.factorization p))]
      have h1 : ∏ p ∈ m.factorization.support with Odd (m.factorization p),
          p ^ (m.factorization p % 2) =
          ∏ p ∈ m.factorization.support with Odd (m.factorization p), p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hodd : Odd (m.factorization p) := (Finset.mem_filter.mp hp).2
        rw [Nat.odd_iff.mp hodd, pow_one]
      have h2 : ∏ p ∈ m.factorization.support with ¬ Odd (m.factorization p),
          p ^ (m.factorization p % 2) = 1 := by
        refine Finset.prod_eq_one fun p hp => ?_
        have heven : ¬ Odd (m.factorization p) := (Finset.mem_filter.mp hp).2
        have hmod : m.factorization p % 2 = 0 := by
          rw [Nat.odd_iff] at heven; omega
        rw [hmod, pow_zero]
      rw [h1, h2, mul_one]
    rw [hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_add, Nat.mod_add_div]
  have hsqf : Squarefree d := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun q hq hdvd => ?_
    -- Each factor in `d` is a distinct prime, so `q^2 ∣ d` is impossible.
    have hprime_s : ∀ p ∈ m.factorization.support.filter (fun p => Odd (m.factorization p)),
        p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ (Finset.mem_filter.mp hp).1)
    have hmem : q ∈ m.factorization.support.filter (fun p => Odd (m.factorization p)) := by
      have hq1 : q ∣ d := (dvd_mul_right q q).trans hdvd
      have ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd hq1
      have hp_prime := hprime_s p hp
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
      rwa [heq]
    have hd_split : d = q * ∏ p ∈ (m.factorization.support.filter
        (fun p => Odd (m.factorization p))).erase q, p :=
      (Finset.mul_prod_erase _ _ hmem).symm
    rw [hd_split] at hdvd
    have hq_rest : q ∣ ∏ p ∈ (m.factorization.support.filter
        (fun p => Odd (m.factorization p))).erase q, p :=
      (mul_dvd_mul_iff_left hq.ne_zero).mp (by simpa [sq] using hdvd)
    obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd hq_rest
    have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
    have hp_prime := hprime_s p (Finset.mem_erase.mp hp).2
    exact hp_ne ((Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp).symm
  refine ⟨d, y, hsqf, hmeq, ⟨y ^ 2, hmeq⟩, ⟨d * y, by rw [hmeq]; ring⟩⟩

/-- Multiplication in `ℤ[√d]` restricted to `ℕ × ℕ`. -/
private def pellMul (d : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  (a.1 * b.1 + d * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def pellPow (d : ℕ) (a : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => pellMul d (pellPow d a k) a

private def IsPell (d x y : ℕ) : Prop :=
  x ^ 2 = d * y ^ 2 + 1

private lemma isPell_mul {d : ℕ} {a b : ℕ × ℕ} (ha : IsPell d a.1 a.2)
    (hb : IsPell d b.1 b.2) : IsPell d (pellMul d a b).1 (pellMul d a b).2 := by
  unfold IsPell pellMul at *
  nlinarith

private lemma pellMul_assoc (d : ℕ) (a b c : ℕ × ℕ) :
    pellMul d (pellMul d a b) c = pellMul d a (pellMul d b c) := by
  unfold pellMul
  ext <;> dsimp <;> ring

private lemma pellMul_one_left (d : ℕ) (a : ℕ × ℕ) : pellMul d (1, 0) a = a := by
  unfold pellMul; ext <;> simp

private lemma pellPow_add (d : ℕ) (a : ℕ × ℕ) (m n : ℕ) :
    pellPow d a (m + n) = pellMul d (pellPow d a m) (pellPow d a n) := by
  induction n with
  | zero =>
    change pellPow d a m = pellMul d (pellPow d a m) (1, 0)
    unfold pellMul; ext <;> simp
  | succ n ih =>
    rw [← Nat.add_assoc, pellPow, pellPow, ih, pellMul_assoc]

private lemma pellPow_mul (d : ℕ) (a : ℕ × ℕ) (m n : ℕ) :
    pellPow d a (m * n) = pellPow d (pellPow d a m) n := by
  induction n with
  | zero => simp [pellPow]
  | succ n ih =>
    rw [Nat.mul_succ, pellPow_add, pellPow, ih]

private lemma isPell_pow {d : ℕ} {a : ℕ × ℕ} (ha : IsPell d a.1 a.2) (k : ℕ) :
    IsPell d (pellPow d a k).1 (pellPow d a k).2 := by
  induction k with
  | zero => simp [pellPow, IsPell]
  | succ k ih => exact isPell_mul ih ha

private lemma pellPow_pos {d : ℕ} {a : ℕ × ℕ} (hd : 2 ≤ d) (ha : IsPell d a.1 a.2)
    (ha2 : 1 ≤ a.2) {k : ℕ} (hk : 1 ≤ k) :
    2 ≤ (pellPow d a k).1 ∧ 1 ≤ (pellPow d a k).2 := by
  have ha1 : 2 ≤ a.1 := by
    unfold IsPell at ha
    nlinarith
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      simp only [pellPow, pellMul_one_left]
      exact ⟨ha1, ha2⟩
    | succ k ih =>
      have ⟨h1, h2⟩ := ih (by omega)
      change 2 ≤ (pellPow d a (k + 1)).1 * a.1 + d * (pellPow d a (k + 1)).2 * a.2 ∧
        1 ≤ (pellPow d a (k + 1)).1 * a.2 + (pellPow d a (k + 1)).2 * a.1
      have hmul1 : 4 ≤ (pellPow d a (k + 1)).1 * a.1 := Nat.mul_le_mul h1 ha1
      have hmul2 : 2 ≤ (pellPow d a (k + 1)).1 * a.2 := Nat.mul_le_mul h1 ha2
      constructor <;> omega

/-- Every positive Pell solution is a positive power of the minimal positive solution. -/
private lemma pell_eq_pow_of_min {d x₁ y₁ : ℕ} (hd : 2 ≤ d) (h1 : IsPell d x₁ y₁)
    (hy₁ : 1 ≤ y₁) (hmin : ∀ x y, IsPell d x y → 1 ≤ y → x₁ ≤ x) :
    ∀ x y, IsPell d x y → 1 ≤ y → ∃ k : ℕ, 1 ≤ k ∧ (x, y) = pellPow d (x₁, y₁) k := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y hxy hy
    have hx₁_ge2 : 2 ≤ x₁ := by unfold IsPell at h1; nlinarith
    have hx_ge : x₁ ≤ x := hmin x y hxy hy
    have hy_ge : y₁ ≤ y := by
      unfold IsPell at h1 hxy
      have hx2 : x₁ ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx_ge 2
      by_contra h; push Not at h
      have hy2 : y ^ 2 < y₁ ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
      nlinarith
    -- Form the quotient `(x + y√d)(x₁ - y₁√d) = x' + y'√d` in `ℤ`.
    have hx'_pos : d * y * y₁ < x * x₁ := by
      have hsq : (d * y * y₁) ^ 2 < (x * x₁) ^ 2 := by
        unfold IsPell at h1 hxy
        nlinarith
      by_contra h; push Not at h
      have := Nat.pow_le_pow_left h 2
      omega
    have hy'_nonneg : x * y₁ ≤ y * x₁ := by
      have hsq : (x * y₁) ^ 2 ≤ (y * x₁) ^ 2 := by
        unfold IsPell at h1 hxy
        nlinarith
      by_contra h; push Not at h
      have := Nat.pow_lt_pow_left h (n := 2) (by norm_num)
      omega
    set x' := x * x₁ - d * y * y₁
    set y' := y * x₁ - x * y₁
    have hxy'_pell : IsPell d x' y' := by
      unfold IsPell at h1 hxy ⊢
      dsimp only [x', y']
      zify [le_of_lt hx'_pos, hy'_nonneg]
      have h1z : (x₁ : ℤ) ^ 2 = (d : ℤ) * (y₁ : ℤ) ^ 2 + 1 := by exact_mod_cast h1
      have hxz : (x : ℤ) ^ 2 = (d : ℤ) * (y : ℤ) ^ 2 + 1 := by exact_mod_cast hxy
      nlinarith
    have hmul : pellMul d (x', y') (x₁, y₁) = (x, y) := by
      unfold pellMul
      ext <;> dsimp only [x', y']
      · zify [le_of_lt hx'_pos, hy'_nonneg]
        have h1z : (x₁ : ℤ) ^ 2 = (d : ℤ) * (y₁ : ℤ) ^ 2 + 1 := by exact_mod_cast h1
        nlinarith
      · zify [le_of_lt hx'_pos, hy'_nonneg]
        have h1z : (x₁ : ℤ) ^ 2 = (d : ℤ) * (y₁ : ℤ) ^ 2 + 1 := by exact_mod_cast h1
        nlinarith
    have hx'_lt : x' < x := by
      have hlt_mul : x * (x₁ - 1) < d * y * y₁ := by
        have hsq : (x * (x₁ - 1)) ^ 2 < (d * y * y₁) ^ 2 := by
          zify [show 1 ≤ x₁ by omega]
          have h1z : (x₁ : ℤ) ^ 2 = (d : ℤ) * (y₁ : ℤ) ^ 2 + 1 := by exact_mod_cast h1
          have hxz : (x : ℤ) ^ 2 = (d : ℤ) * (y : ℤ) ^ 2 + 1 := by exact_mod_cast hxy
          have hge_z : (x₁ : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx_ge
          have hx1_z : (2 : ℤ) ≤ (x₁ : ℤ) := by exact_mod_cast hx₁_ge2
          have hdiff : ((d : ℤ) * y * y₁) ^ 2 - ((x : ℤ) * (x₁ - 1)) ^ 2 =
              ((x₁ : ℤ) - 1) * (2 * (x : ℤ) ^ 2 - x₁ - 1) := by
            have hd2 : (d : ℤ) ^ 2 * (y : ℤ) ^ 2 * (y₁ : ℤ) ^ 2 =
                ((x : ℤ) ^ 2 - 1) * ((x₁ : ℤ) ^ 2 - 1) := by
              nlinarith
            nlinarith
          nlinarith
        by_contra h; push Not at h
        have := Nat.pow_le_pow_left h 2
        omega
      have hx1_sub : x * (x₁ - 1) + x = x * x₁ := by
        zify [show 1 ≤ x₁ by omega]; ring
      omega
    by_cases hy0 : y' = 0
    · have hx'1 : x' = 1 := by
        unfold IsPell at hxy'_pell
        rw [hy0] at hxy'_pell
        nlinarith
      refine ⟨1, le_rfl, ?_⟩
      rw [pellPow, pellPow, pellMul_one_left]
      rw [hx'1, hy0, pellMul_one_left] at hmul
      exact hmul.symm
    · obtain ⟨k, hk, hrec⟩ := ih x' hx'_lt y' hxy'_pell (Nat.pos_of_ne_zero hy0)
      refine ⟨k + 1, by omega, ?_⟩
      rw [pellPow, ← hrec, hmul]

/-- Explicit binomial expansion for the second coordinate of `(X + Y√d)^q` for odd `q`. -/
private def oddQuot (d X Y q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ((q + 1) / 2),
    Nat.choose q (2 * j + 1) * X ^ (q - 1 - 2 * j) * (d * Y ^ 2) ^ j

private lemma pellPow_eq_zsqrtd (d : ℕ) (a : ℕ × ℕ) (n : ℕ) :
    ((pellPow d a n).1 : ℤ) = ((⟨(a.1 : ℤ), (a.2 : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ n).re ∧
    ((pellPow d a n).2 : ℤ) = ((⟨(a.1 : ℤ), (a.2 : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ n).im := by
  induction n with
  | zero => simp [pellPow]
  | succ n ih =>
    rw [pellPow, pow_succ]
    simp only [pellMul, Nat.cast_add, Nat.cast_mul, ih.1, ih.2]
    rcases ((⟨(a.1 : ℤ), (a.2 : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ n) with ⟨r, i⟩
    constructor <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

private lemma zsqrtd_sum_im {d : ℤ} {α : Type*} (s : Finset α) (f : α → Zsqrtd d) :
    (∑ x ∈ s, f x).im = ∑ x ∈ s, (f x).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]

private lemma pellPow_odd_second (d X Y q : ℕ) (hq : Odd q) :
    (pellPow d (X, Y) q).2 = Y * oddQuot d X Y q := by
  have hz := (pellPow_eq_zsqrtd d (X, Y) q).2
  have hsplit : (⟨(X : ℤ), (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) = ⟨X, 0⟩ + ⟨0, Y⟩ := by
    ext <;> simp
  rw [hsplit, Commute.add_pow (Commute.all _ _), zsqrtd_sum_im] at hz
  have hpowX : ∀ m : ℕ, (⟨(X : ℤ), 0⟩ : Zsqrtd (d : ℤ)) ^ m = ⟨(X : ℤ) ^ m, 0⟩ := by
    intro m; induction m with
    | zero => ext <;> simp
    | succ m ih => rw [pow_succ, ih]; ext <;> simp [pow_succ]
  have hpowY_even : ∀ j : ℕ,
      (⟨0, (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ (2 * j) = ⟨((d : ℤ) * (Y : ℤ) ^ 2) ^ j, 0⟩ := by
    intro j; induction j with
    | zero => ext <;> simp
    | succ j ih =>
      have : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
      rw [this, pow_succ, pow_succ, ih]
      ext
      · simp [pow_succ]; ring
      · simp [pow_succ]
  have hpowY_odd : ∀ j : ℕ,
      (⟨0, (Y : ℤ)⟩ : Zsqrtd (d : ℤ)) ^ (2 * j + 1) = ⟨0, (Y : ℤ) * ((d : ℤ) * (Y : ℤ) ^ 2) ^ j⟩ := by
    intro j
    rw [pow_succ, hpowY_even]
    ext
    · simp
    · simp [mul_comm]
  -- Reindex by `k = q - m` so the power of `⟨0, Y⟩` is `k`.
  rw [← Finset.sum_range_reflect] at hz
  simp only [Nat.add_sub_cancel] at hz
  have hterm : ∀ k ∈ Finset.range (q + 1),
      ((⟨(X : ℤ), 0⟩ : Zsqrtd (d : ℤ)) ^ (q - k) * ⟨0, (Y : ℤ)⟩ ^ (q - (q - k)) *
        (q.choose (q - k) : Zsqrtd (d : ℤ))).im =
      if Odd k then
        (Y : ℤ) * (q.choose k * (X : ℤ) ^ (q - k) * ((d : ℤ) * (Y : ℤ) ^ 2) ^ (k / 2))
      else 0 := by
    intro k hk
    have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.sub_sub_self hkq, Nat.choose_symm hkq, hpowX]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hnot : ¬ Odd (j + j) := by rw [Nat.odd_iff]; omega
      rw [show j + j = 2 * j by omega, hpowY_even]
      simp
    · have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
      rw [hpowY_odd, show (2 * j + 1) / 2 = j by omega]
      simp [hodd, Zsqrtd.im_mul, Zsqrtd.re_mul]
      ring
  have hsum_z : ((pellPow d (X, Y) q).2 : ℤ) =
      ((Y * oddQuot d X Y q : ℕ) : ℤ) := by
    rw [hz, Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hbij : (Finset.range (q + 1)).filter Odd =
        (Finset.range ((q + 1) / 2)).image (fun j => 2 * j + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, j, rfl⟩
        exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rcases hq with ⟨t, rfl⟩
        exact ⟨by omega, j, rfl⟩
    rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
    unfold oddQuot
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (2 * j + 1) / 2 = j := by omega
    have h2 : q - (2 * j + 1) = q - 1 - 2 * j := by omega
    rw [h1, h2]
  exact_mod_cast hsum_z

private lemma oddQuot_gt {d X Y q : ℕ} (hX : 2 ≤ X) (hq_prime : q.Prime) (hq2 : q ≠ 2) :
    q < oddQuot d X Y q := by
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; omega
  have h0 : 0 ∈ Finset.range ((q + 1) / 2) := by
    rw [Finset.mem_range]; omega
  have hterm0 : q * X ^ (q - 1) ≤ oddQuot d X Y q := by
    unfold oddQuot
    have hle := Finset.single_le_sum
      (f := fun j => Nat.choose q (2 * j + 1) * X ^ (q - 1 - 2 * j) * (d * Y ^ 2) ^ j)
      (fun _ _ => Nat.zero_le _) h0
    simp only [mul_zero, zero_add, Nat.sub_zero, Nat.choose_one_right, pow_zero, mul_one] at hle
    exact hle
  have hpow : 2 ≤ X ^ (q - 1) := by
    calc 2 ≤ 2 ^ (q - 1) := Nat.le_self_pow (by omega) 2
      _ ≤ X ^ (q - 1) := Nat.pow_le_pow_left hX (q - 1)
  nlinarith

private lemma oddQuot_mod_Y {d X Y q : ℕ} (hXY : IsPell d X Y) (hq : Odd q) :
    oddQuot d X Y q ≡ q [MOD Y] := by
  unfold oddQuot
  have h0 : 0 ∈ Finset.range ((q + 1) / 2) := by
    rcases hq with ⟨t, rfl⟩; rw [Finset.mem_range]; omega
  rw [← Finset.add_sum_erase _ _ h0]
  have hrest : ∑ j ∈ (Finset.range ((q + 1) / 2)).erase 0,
      Nat.choose q (2 * j + 1) * X ^ (q - 1 - 2 * j) * (d * Y ^ 2) ^ j ≡ 0 [MOD Y] := by
    rw [Nat.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun j hj => ?_
    have hjpos : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
    have hY_dvd : Y ∣ (d * Y ^ 2) ^ j := by
      have h1 : Y ∣ d * Y ^ 2 := ⟨d * Y, by ring⟩
      exact h1.trans (dvd_pow_self _ (by omega))
    exact dvd_mul_of_dvd_right hY_dvd _
  have hfirst : Nat.choose q 1 * X ^ (q - 1) * (d * Y ^ 2) ^ 0 ≡ q [MOD Y] := by
    rw [Nat.choose_one_right, pow_zero, mul_one]
    rcases hq with ⟨t, rfl⟩
    have hX2 : X ^ 2 ≡ 1 [MOD Y] := by
      unfold IsPell at hXY
      rw [hXY]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (show Y ∣ d * Y ^ 2 from ⟨d * Y, by ring⟩)).add_right 1
    have hXt : X ^ (2 * t) ≡ 1 [MOD Y] := by
      rw [pow_mul]
      simpa using hX2.pow t
    have hsub : 2 * t + 1 - 1 = 2 * t := by omega
    rw [hsub]
    simpa using hXt.mul_left (2 * t + 1)
  simpa using hfirst.add hrest

private lemma oddQuot_not_dvd_sq {d X Y q : ℕ} (hXY : IsPell d X Y) (hq_prime : q.Prime)
    (hq2 : q ≠ 2) (hqY : q ∣ Y) : ¬ q ^ 2 ∣ oddQuot d X Y q := by
  have hq_odd : Odd q := hq_prime.odd_of_ne_two hq2
  unfold oddQuot
  have h0 : 0 ∈ Finset.range ((q + 1) / 2) := by
    rcases hq_odd with ⟨t, rfl⟩; rw [Finset.mem_range]; omega
  rw [← Finset.add_sum_erase _ _ h0]
  have hrest : q ^ 2 ∣ ∑ j ∈ (Finset.range ((q + 1) / 2)).erase 0,
      Nat.choose q (2 * j + 1) * X ^ (q - 1 - 2 * j) * (d * Y ^ 2) ^ j := by
    refine Finset.dvd_sum fun j hj => ?_
    have hjpos : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
    have h1 : q ^ 2 ∣ d * Y ^ 2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqY 2) d
    exact dvd_mul_of_dvd_right (h1.trans (dvd_pow_self _ (by omega))) _
  have hfirst : Nat.choose q 1 * X ^ (q - 1) * (d * Y ^ 2) ^ 0 ≡ q [MOD q ^ 2] := by
    rw [Nat.choose_one_right, pow_zero, mul_one]
    rcases hq_odd with ⟨t, rfl⟩
    have hX2 : X ^ 2 ≡ 1 [MOD (2 * t + 1)] := by
      unfold IsPell at hXY
      rw [hXY]
      have hdvd : 2 * t + 1 ∣ d * Y ^ 2 := dvd_mul_of_dvd_right (hqY.trans (dvd_pow_self Y (by norm_num))) d
      rcases hdvd with ⟨c, hc⟩
      rw [hc, Nat.ModEq]
      simp [Nat.add_mod]
    have hXt : X ^ (2 * t) ≡ 1 [MOD (2 * t + 1)] := by
      rw [pow_mul]
      simpa using hX2.pow t
    have hsub : 2 * t + 1 - 1 = 2 * t := by omega
    rw [hsub]
    have := hXt.mul_left' (2 * t + 1)
    simpa [sq] using this
  intro hdvd
  have hfirst_dvd : q ^ 2 ∣ Nat.choose q 1 * X ^ (q - 1) * (d * Y ^ 2) ^ 0 :=
    (Nat.dvd_add_left hrest).mp hdvd
  have hq_dvd : q ^ 2 ∣ q := by
    rw [← Nat.modEq_zero_iff_dvd] at hfirst_dvd ⊢
    exact hfirst.symm.trans hfirst_dvd
  have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq_prime.pos hq_dvd
  have hq2' : 2 ≤ q := hq_prime.two_le
  nlinarith

private lemma oddQuot_odd_of_odd_Y {d X Y q : ℕ} (hXY : IsPell d X Y) (hq : Odd q)
    (_hY : ¬ 2 ∣ Y) : ¬ 2 ∣ oddQuot d X Y q := by
  rcases hq with ⟨t, rfl⟩
  have hrange : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  unfold oddQuot
  rw [hrange]
  by_cases hdy : 2 ∣ d * Y ^ 2
  · -- Only the `j = 0` term is odd.
    have h0 : 0 ∈ Finset.range (t + 1) := by simp
    rw [← Finset.add_sum_erase _ _ h0]
    have hrest : 2 ∣ ∑ j ∈ (Finset.range (t + 1)).erase 0,
        Nat.choose (2 * t + 1) (2 * j + 1) * X ^ (2 * t + 1 - 1 - 2 * j) * (d * Y ^ 2) ^ j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hjpos : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
      exact dvd_mul_of_dvd_right (hdy.trans (dvd_pow_self _ (by omega))) _
    have hX_odd : ¬ 2 ∣ X := by
      intro hX
      unfold IsPell at hXY
      have h1 : 2 ∣ X ^ 2 := hX.trans (dvd_pow_self X (by norm_num))
      have h2 : 2 ∣ 1 := (Nat.dvd_add_right hdy).mp (hXY ▸ h1)
      omega
    have hfirst_odd : ¬ 2 ∣ Nat.choose (2 * t + 1) 1 * X ^ (2 * t) * (d * Y ^ 2) ^ 0 := by
      rw [Nat.choose_one_right, pow_zero, mul_one]
      intro h2
      rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2 with h2q | h2X
      · omega
      · exact hX_odd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2X)
    intro hsum
    have h1 := (Nat.dvd_add_left hrest).mp hsum
    exact hfirst_odd (by simpa using h1)
  · -- `d * Y^2` is odd, so `X^2 = d * Y^2 + 1` is even, hence `2 ∣ X`; only `j = t` is odd.
    have hX_even : 2 ∣ X := by
      unfold IsPell at hXY
      have hX2 : 2 ∣ X ^ 2 := by
        rw [hXY]
        omega
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two hX2
    rw [Finset.sum_range_succ]
    have hrest : 2 ∣ ∑ j ∈ Finset.range t,
        Nat.choose (2 * t + 1) (2 * j + 1) * X ^ (2 * t + 1 - 1 - 2 * j) * (d * Y ^ 2) ^ j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hjt : j < t := Finset.mem_range.mp hj
      have hexp : 1 ≤ 2 * t + 1 - 1 - 2 * j := by omega
      have h2X : 2 ∣ X ^ (2 * t + 1 - 1 - 2 * j) := hX_even.trans (dvd_pow_self X (by omega))
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2X _) _
    have hlast : Nat.choose (2 * t + 1) (2 * t + 1) * X ^ (2 * t + 1 - 1 - 2 * t) *
        (d * Y ^ 2) ^ t = (d * Y ^ 2) ^ t := by
      rw [Nat.choose_self, show 2 * t + 1 - 1 - 2 * t = 0 by omega, pow_zero, mul_one, one_mul]
    rw [hlast]
    intro hsum
    have hlast_even : 2 ∣ (d * Y ^ 2) ^ t := (Nat.dvd_add_right hrest).mp hsum
    exact hdy (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hlast_even)

/-- Conic `a^2 - d * b^2 = 1` over `ZMod p` has at most `2 * p` points. -/
private lemma card_conic_mod_p_le {p : ℕ} [Fact p.Prime] (d : ℕ) :
    (Finset.univ.filter fun ab : ZMod p × ZMod p =>
      ab.1 ^ 2 - (d : ZMod p) * ab.2 ^ 2 = 1).card ≤ 2 * p := by
  set E₀ := Finset.univ.filter fun ab : ZMod p × ZMod p =>
    ab.1 ^ 2 - (d : ZMod p) * ab.2 ^ 2 = 1
  have hfib : E₀.card = ∑ b : ZMod p, (E₀.filter fun ab => ab.2 = b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)]
    intro _ _; exact Finset.mem_univ _
  change E₀.card ≤ 2 * p
  rw [hfib]
  calc ∑ b : ZMod p, (E₀.filter fun ab => ab.2 = b).card
      ≤ ∑ _b : ZMod p, 2 := by
        refine Finset.sum_le_sum fun b _ => ?_
        set F := E₀.filter fun ab => ab.2 = b
        by_cases hne : F.Nonempty
        · obtain ⟨⟨a₁, b₁⟩, h1⟩ := hne
          have hsub : F ⊆ {(a₁, b), (-a₁, b)} := by
            intro ⟨a, b'⟩ hab
            simp only [F, E₀, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hab
            rcases h1 with ⟨heq1, rfl⟩
            rcases hab with ⟨heq2, rfl⟩
            have hsq : a ^ 2 = a₁ ^ 2 := by linear_combination heq2 - heq1
            have hor : a = a₁ ∨ a = -a₁ := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true]
            exact hor
          calc F.card ≤ ({(a₁, b), (-a₁, b)} : Finset (ZMod p × ZMod p)).card :=
                Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    _ = 2 * p := by simp [ZMod.card, mul_comm]

/-- If `p` is an odd prime with `p ∤ Y` and `p ∣ (pellPow d (X, Y) q).2` for an odd prime `q`,
then `q ≤ 2 * p`. -/
private lemma prime_le_two_mul_of_dvd_pellPow {d X Y p q : ℕ} (hXY : IsPell d X Y)
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpY : ¬ p ∣ Y) (hpY' : p ∣ (pellPow d (X, Y) q).2) : q ≤ 2 * p := by
  have : Fact p.Prime := ⟨hp⟩
  set E₀ := Finset.univ.filter fun ab : ZMod p × ZMod p =>
    ab.1 ^ 2 - (d : ZMod p) * ab.2 ^ 2 = 1
  let mulP : ZMod p × ZMod p → ZMod p × ZMod p → ZMod p × ZMod p :=
    fun a b => (a.1 * b.1 + (d : ZMod p) * a.2 * b.2, a.1 * b.2 + a.2 * b.1)
  let invP : ZMod p × ZMod p → ZMod p × ZMod p := fun a => (a.1, -a.2)
  let powP : (ZMod p × ZMod p) → ℕ → ZMod p × ZMod p := fun a n =>
    Nat.rec (1, 0) (fun _ acc => mulP acc a) n
  have hmul_assoc : ∀ a b c, mulP (mulP a b) c = mulP a (mulP b c) := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; ext <;> dsimp [mulP] <;> ring
  have hmul_one : ∀ a, mulP a (1, 0) = a := by
    intro ⟨a1, a2⟩; ext <;> simp [mulP]
  have hone_mul : ∀ a, mulP (1, 0) a = a := by
    intro ⟨a1, a2⟩; ext <;> simp [mulP]
  have hmul_inv : ∀ a ∈ E₀, mulP a (invP a) = (1, 0) := by
    intro ⟨a1, a2⟩ ha
    simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    ext <;> dsimp [mulP, invP]
    · linear_combination ha
    · ring
  have hmul_mem : ∀ a ∈ E₀, ∀ b ∈ E₀, mulP a b ∈ E₀ := by
    intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb
    simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    dsimp [mulP]
    linear_combination (b1 ^ 2 - (d : ZMod p) * b2 ^ 2) * ha + hb
  have hpow_add : ∀ a m n, powP a (m + n) = mulP (powP a m) (powP a n) := by
    intro a m n
    induction n with
    | zero => simpa [powP] using (hmul_one (powP a m)).symm
    | succ n ih =>
      change powP a (m + n + 1) = mulP (powP a m) (mulP (powP a n) a)
      change mulP (powP a (m + n)) a = _
      rw [ih, hmul_assoc]
  have hpow_mul : ∀ a m n, powP a (m * n) = powP (powP a m) n := by
    intro a m n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ, hpow_add]
      change mulP (powP a (m * n)) (powP a m) = mulP (powP (powP a m) n) (powP a m)
      rw [ih]
  have hpow_mem : ∀ a ∈ E₀, ∀ n, powP a n ∈ E₀ := by
    intro a ha n
    induction n with
    | zero => simp [E₀, powP]
    | succ n ih => exact hmul_mem _ ih _ ha
  have hpow_pell : ∀ n, powP ((X : ZMod p), (Y : ZMod p)) n =
      (((pellPow d (X, Y) n).1 : ZMod p), ((pellPow d (X, Y) n).2 : ZMod p)) := by
    intro n
    induction n with
    | zero => ext <;> simp [powP, pellPow]
    | succ n ih =>
      change mulP (powP ((X : ZMod p), (Y : ZMod p)) n) ((X : ZMod p), (Y : ZMod p)) = _
      rw [ih, pellPow]
      ext <;> simp [mulP, pellMul]
  set g : ZMod p × ZMod p := ((X : ZMod p), (Y : ZMod p))
  have hg_mem : g ∈ E₀ := by
    simp only [E₀, g, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := congrArg (Nat.cast (R := ZMod p)) hXY
    push_cast at h
    linear_combination h
  have hY_ne : (Y : ZMod p) ≠ 0 := by
    intro h0; exact hpY ((ZMod.natCast_eq_zero_iff Y p).mp h0)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hp.two_le
    omega
  have hgq_snd : (powP g q).2 = 0 := by
    rw [hpow_pell]
    exact (ZMod.natCast_eq_zero_iff _ p).mpr hpY'
  have hgq_mem : powP g q ∈ E₀ := hpow_mem g hg_mem q
  set h := powP g 2
  have hh_mem : h ∈ E₀ := hpow_mem g hg_mem 2
  have hhq : powP h q = (1, 0) := by
    rw [← hpow_mul, mul_comm, hpow_mul]
    have hq_sq : (powP g q).1 ^ 2 = 1 := by
      simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hgq_mem
      rw [hgq_snd] at hgq_mem
      linear_combination hgq_mem
    change mulP (mulP (1, 0) (powP g q)) (powP g q) = (1, 0)
    rw [hone_mul]
    ext <;> dsimp [mulP]
    · rw [hgq_snd]; linear_combination hq_sq
    · rw [hgq_snd]; ring
  have hh_ne : h ≠ (1, 0) := by
    intro hh1
    have h2XY : 2 * (X : ZMod p) * (Y : ZMod p) = 0 := by
      have hsnd := congrArg Prod.snd hh1
      change (mulP (mulP (1, 0) g) g).2 = 0 at hsnd
      rw [hone_mul] at hsnd
      dsimp [mulP, g] at hsnd
      linear_combination hsnd
    have hX0 : (X : ZMod p) = 0 := by
      have h1 : 2 * (X : ZMod p) = 0 := (mul_eq_zero.mp h2XY).resolve_right hY_ne
      exact (mul_eq_zero.mp h1).resolve_left h2_ne
    -- If `X ≡ 0 [MOD p]`, then `g^2 = (-1, 0)` and `g^q = (-1)^t * g` has nonzero second coord!
    have hdY2 : (d : ZMod p) * (Y : ZMod p) ^ 2 = -1 := by
      simp only [E₀, g, Finset.mem_filter, Finset.mem_univ, true_and] at hg_mem
      rw [hX0] at hg_mem
      linear_combination -hg_mem
    have hg2 : powP g 2 = (-1, 0) := by
      change mulP (mulP (1, 0) g) g = (-1, 0)
      rw [hone_mul]
      ext <;> dsimp [mulP, g]
      · rw [hX0]; linear_combination hdY2
      · rw [hX0]; ring
    have hg_odd : ∀ t, powP g (2 * t + 1) = (((-1 : ZMod p) ^ t) * 0, ((-1 : ZMod p) ^ t) * (Y : ZMod p)) := by
      intro t
      induction t with
      | zero =>
        change mulP (1, 0) g = _
        rw [hone_mul]
        ext <;> simp [g, hX0]
      | succ t ih =>
        have hidx : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
        have hstep := hpow_add g (2 * t + 1) 2
        rw [hidx, hstep, ih, hg2]
        ext <;> simp [mulP, pow_succ]
    rcases hq.odd_of_ne_two hq2 with ⟨t, rfl⟩
    have hval := congrArg Prod.snd (hg_odd t)
    dsimp at hval
    have hneg1 : (-1 : ZMod p) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
    exact (mul_ne_zero hneg1 hY_ne) (hval.symm.trans hgq_snd)
  -- Now `powP h` is injective on `Finset.range q`.
  have hinj : Set.InjOn (powP h) (Finset.range q : Set ℕ) := by
    have hlt_contra : ∀ i j, i ∈ (Finset.range q : Set ℕ) → j ∈ (Finset.range q : Set ℕ) →
        powP h i = powP h j → i < j → False := by
      intro i j _ hj hij hlt
      have hdiff_pow : powP h (j - i) = (1, 0) := by
        have heq : mulP (powP h i) (powP h (j - i)) = powP h i := by
          rw [← hpow_add, Nat.add_sub_cancel' (le_of_lt hlt), hij]
        have hinv := congrArg (fun z => mulP z (invP (powP h i))) heq
        have hcomm : ∀ a b, mulP a b = mulP b a := by
          intro ⟨a1, a2⟩ ⟨b1, b2⟩; ext <;> dsimp [mulP] <;> ring
        rw [hcomm, ← hmul_assoc, hcomm (invP _), hmul_inv _ (hpow_mem h hh_mem i), hone_mul] at hinv
        exact hinv
      have hlt_q : j - i < q := by
        have hjq : j < q := Finset.mem_range.mp hj
        omega
      have hpos : 0 < j - i := by omega
      have hcop : Nat.Coprime (j - i) q :=
        (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt_q)).symm
      have hgcd_pow : ∀ a b, powP h a = (1, 0) → powP h b = (1, 0) → powP h (Nat.gcd a b) = (1, 0) := by
        intro a
        induction a using Nat.strong_induction_on with
        | ind a ih =>
          intro b ha hb
          by_cases ha0 : a = 0
          · subst ha0; simpa using hb
          · rw [Nat.gcd_rec]
            refine ih (b % a) (Nat.mod_lt b (Nat.pos_of_ne_zero ha0)) a ?_ ha
            have hdiv : powP h (a * (b / a)) = (1, 0) := by
              rw [hpow_mul, ha]
              clear ha hb hcop hlt_q hpos hdiff_pow
              induction (b / a) with
              | zero => rfl
              | succ k ihk => change mulP (powP (1, 0) k) (1, 0) = (1, 0); rw [ihk, hmul_one]
            have hsplit : powP h (a * (b / a) + b % a) = (1, 0) := by
              rwa [Nat.div_add_mod]
            rw [hpow_add, hdiv, hone_mul] at hsplit
            exact hsplit
      have h1 : powP h 1 = (1, 0) := by
        have := hgcd_pow (j - i) q hdiff_pow hhq
        rwa [hcop.gcd_eq_one] at this
      change mulP (1, 0) h = (1, 0) at h1
      rw [hone_mul] at h1
      exact hh_ne h1
    intro i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_contra i j hi hj hij hlt
    · exact hlt_contra j i hj hi hij.symm hlt
  have hmaps : Set.MapsTo (powP h) (Finset.range q : Set ℕ) (E₀ : Set (ZMod p × ZMod p)) :=
    fun i _ => hpow_mem h hh_mem i
  have hcard : (Finset.range q).card ≤ E₀.card := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range] at hcard
  exact hcard.trans (card_conic_mod_p_le d)

/-- Key Størmer step: raising `(X, Y)` to a prime power `q` strictly increases `ω(Y)` and,
if the result is `B`-smooth, forces `q ≤ 2 * B`. -/
private lemma stormer_prime_step {d X Y q B : ℕ} (hXY : IsPell d X Y) (hX : 2 ≤ X)
    (hY : 1 ≤ Y) (hq : q.Prime) (hB : 2 ≤ B)
    (hsmooth : IsSmooth B (pellPow d (X, Y) q).2) :
    Y ∣ (pellPow d (X, Y) q).2 ∧
    Y.primeFactors.card < (pellPow d (X, Y) q).2.primeFactors.card ∧
    q ≤ 2 * B := by
  set Y' := (pellPow d (X, Y) q).2
  by_cases hq2 : q = 2
  · subst hq2
    have hY'eq : Y' = 2 * X * Y := by
      change (pellPow d (X, Y) 2).2 = 2 * X * Y
      simp [pellPow, pellMul]; ring
    have hdvd : Y ∣ Y' := ⟨2 * X, by rw [hY'eq]; ring⟩
    have hY'ne : Y' ≠ 0 := by rw [hY'eq]; positivity
    have hsub : Y.primeFactors ⊆ Y'.primeFactors :=
      Nat.primeFactors_mono hdvd hY'ne
    set p := X.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hpX : p ∣ X := Nat.minFac_dvd X
    have hpY' : p ∈ Y'.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, by rw [hY'eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpX 2) Y, hY'ne⟩
    have hpY : p ∉ Y.primeFactors := by
      intro hmem
      have hpdvdY := (Nat.mem_primeFactors.mp hmem).2.1
      unfold IsPell at hXY
      have h1 : p ∣ X ^ 2 := hpX.trans (dvd_pow_self X (by norm_num))
      have h2 : p ∣ d * Y ^ 2 := dvd_mul_of_dvd_right (hpdvdY.trans (dvd_pow_self Y (by norm_num))) d
      have h3 : p ∣ 1 := (Nat.dvd_add_right h2).mp (hXY ▸ h1)
      exact hp_prime.not_dvd_one h3
    have hlt : Y.primeFactors.card < Y'.primeFactors.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hpY (heq ▸ hpY')⟩)
    exact ⟨hdvd, hlt, by omega⟩
  · have hq_odd : Odd q := hq.odd_of_ne_two hq2
    have hY'eq : Y' = Y * oddQuot d X Y q := pellPow_odd_second d X Y q hq_odd
    have hdvd : Y ∣ Y' := ⟨oddQuot d X Y q, hY'eq⟩
    have hQ_gt : q < oddQuot d X Y q := oddQuot_gt hX hq hq2
    have hY'ne : Y' ≠ 0 := by rw [hY'eq]; exact Nat.mul_ne_zero (by omega) (by omega)
    have hsub : Y.primeFactors ⊆ Y'.primeFactors := Nat.primeFactors_mono hdvd hY'ne
    by_cases hq_new : q ∣ oddQuot d X Y q ∧ ¬ q ∣ Y
    · have hqY' : q ∈ Y'.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, by rw [hY'eq]; exact dvd_mul_of_dvd_right hq_new.1 Y, hY'ne⟩
      have hqY : q ∉ Y.primeFactors := fun h => hq_new.2 (Nat.mem_primeFactors.mp h).2.1
      have hlt : Y.primeFactors.card < Y'.primeFactors.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hqY (heq ▸ hqY')⟩)
      have hqB : q ≤ B := hsmooth q hq (by rw [hY'eq]; exact dvd_mul_of_dvd_right hq_new.1 Y)
      exact ⟨hdvd, hlt, by omega⟩
    · -- In the remaining case, `oddQuot d X Y q` has a prime divisor `p ≠ q`.
      have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ oddQuot d X Y q ∧ p ≠ q := by
        by_cases hqQ : q ∣ oddQuot d X Y q
        · have hqY : q ∣ Y := by
            by_contra hnot; exact hq_new ⟨hqQ, hnot⟩
          have hnot_sq : ¬ q ^ 2 ∣ oddQuot d X Y q := oddQuot_not_dvd_sq hXY hq hq2 hqY
          rcases hqQ with ⟨r, hr⟩
          have hr_gt1 : 1 < r := by nlinarith
          set p := r.minFac
          have hp_prime : p.Prime := Nat.minFac_prime (by omega)
          have hpr : p ∣ r := Nat.minFac_dvd r
          have hp_ne : p ≠ q := by
            intro heq
            apply hnot_sq
            rw [hr, sq]
            exact mul_dvd_mul_left q (heq ▸ hpr)
          exact ⟨p, hp_prime, hr ▸ dvd_mul_of_dvd_right hpr q, hp_ne⟩
        · set p := (oddQuot d X Y q).minFac
          have hp_prime : p.Prime := Nat.minFac_prime (by have := hq.two_le; omega)
          have hpQ : p ∣ oddQuot d X Y q := Nat.minFac_dvd _
          have hp_ne : p ≠ q := by intro heq; exact hqQ (heq ▸ hpQ)
          exact ⟨p, hp_prime, hpQ, hp_ne⟩
      obtain ⟨p, hp_prime, hpQ, hp_ne⟩ := hex_p
      have hpY : ¬ p ∣ Y := by
        intro hpdvdY
        have hmod : oddQuot d X Y q ≡ q [MOD Y] := oddQuot_mod_Y hXY hq_odd
        have hmodp : oddQuot d X Y q ≡ q [MOD p] := hmod.of_dvd hpdvdY
        have hpdvdq : p ∣ q := by
          rw [← Nat.modEq_zero_iff_dvd] at hpQ ⊢
          exact hmodp.symm.trans hpQ
        exact hp_ne ((Nat.prime_dvd_prime_iff_eq hp_prime hq).mp hpdvdq)
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact oddQuot_odd_of_odd_Y hXY hq_odd hpY hpQ
      have hpY'dvd : p ∣ Y' := by rw [hY'eq]; exact dvd_mul_of_dvd_right hpQ Y
      have hpY' : p ∈ Y'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpY'dvd, hY'ne⟩
      have hpY_not : p ∉ Y.primeFactors := fun h => hpY (Nat.mem_primeFactors.mp h).2.1
      have hlt : Y.primeFactors.card < Y'.primeFactors.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hpY_not (heq ▸ hpY')⟩)
      have hpB : p ≤ B := hsmooth p hp_prime hpY'dvd
      have hq_le : q ≤ 2 * p :=
        prime_le_two_mul_of_dvd_pellPow hXY hp_prime hp2 hq hq2 hpY hpY'dvd
      exact ⟨hdvd, hlt, by omega⟩

/-- For any fixed `d ≥ 2`, `B ≥ 2`, and `k ≥ 1`, if `(pellPow d (x₁, y₁) k).2` is `B`-smooth,
then `k ≤ (2 * B) ^ (B + 1)`. -/
private lemma stormer_exponent_bound {d x₁ y₁ B : ℕ} (hd : 2 ≤ d) (h1 : IsPell d x₁ y₁)
    (hy₁ : 1 ≤ y₁) (hB : 2 ≤ B) :
    ∀ k : ℕ, 1 ≤ k → IsSmooth B (pellPow d (x₁, y₁) k).2 →
      k.primeFactorsList.length ≤ (pellPow d (x₁, y₁) k).2.primeFactors.card ∧
      ∀ q ∈ k.primeFactorsList, q ≤ 2 * B := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hsmooth
    by_cases hk1 : k = 1
    · subst hk1
      simp
    · set q := k.minFac
      have hq : q.Prime := Nat.minFac_prime hk1
      have hqk : q ∣ k := Nat.minFac_dvd k
      set m := k / q
      have hkm : k = m * q := (Nat.div_mul_cancel hqk).symm
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hqk) hq.pos
      have hm_lt : m < k := Nat.div_lt_self (by omega) hq.one_lt
      have hpow_eq : pellPow d (x₁, y₁) k = pellPow d (pellPow d (x₁, y₁) m) q := by
        rw [hkm, pellPow_mul]
      have hPm_pell : IsPell d (pellPow d (x₁, y₁) m).1 (pellPow d (x₁, y₁) m).2 :=
        isPell_pow h1 m
      have ⟨hXm, hYm⟩ := pellPow_pos (a := (x₁, y₁)) hd h1 hy₁ hm_pos
      have hsmooth_q : IsSmooth B (pellPow d (pellPow d (x₁, y₁) m) q).2 := by
        rwa [← hpow_eq]
      have ⟨hdvd_m, hcard_lt, hq_le⟩ := stormer_prime_step hPm_pell hXm hYm hq hB hsmooth_q
      have hsmooth_m : IsSmooth B (pellPow d (x₁, y₁) m).2 :=
        isSmooth_of_dvd hsmooth_q hdvd_m
      have ⟨ih_len, ih_primes⟩ := ih m hm_lt hm_pos hsmooth_m
      have hperm : k.primeFactorsList.Perm (q :: m.primeFactorsList) := by
        rw [hkm, mul_comm]
        simpa [Nat.primeFactorsList_prime hq] using
          Nat.perm_primeFactorsList_mul hq.ne_zero (by omega : m ≠ 0)
      constructor
      · rw [hperm.length_eq, List.length_cons, hpow_eq]
        simp only [Prod.mk.eta] at hcard_lt
        omega
      · intro r hr
        rw [hperm.mem_iff, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact hq_le
        · exact ih_primes r hr

private lemma finite_smooth_pell_y (d B : ℕ) (hd : 2 ≤ d) (hB : 2 ≤ B) :
    {y : ℕ | 1 ≤ y ∧ (∃ x, IsPell d x y) ∧ IsSmooth B y}.Finite := by
  by_cases hne : ∃ x : ℕ, ∃ y : ℕ, 1 ≤ y ∧ IsPell d x y
  · classical
    set x₁ := Nat.find hne
    have hx₁_spec : ∃ y : ℕ, 1 ≤ y ∧ IsPell d x₁ y := Nat.find_spec hne
    obtain ⟨y₁, hy₁, h1⟩ := hx₁_spec
    have hmin : ∀ x y, IsPell d x y → 1 ≤ y → x₁ ≤ x := fun x y hxy hy =>
      Nat.find_min' hne ⟨y, hy, hxy⟩
    set K := (2 * B) ^ (B + 1)
    refine ((Finset.range (K + 1)).image (fun k => (pellPow d (x₁, y₁) k).2)).finite_toSet.subset ?_
    rintro y ⟨hy1, ⟨x, hxy⟩, hsmooth⟩
    obtain ⟨k, hk1, hxy_eq⟩ := pell_eq_pow_of_min hd h1 hy₁ hmin x y hxy hy1
    have hy_eq : y = (pellPow d (x₁, y₁) k).2 := congrArg Prod.snd hxy_eq
    have hsmooth_k : IsSmooth B (pellPow d (x₁, y₁) k).2 := hy_eq ▸ hsmooth
    have ⟨hlen, hprimes⟩ := stormer_exponent_bound hd h1 hy₁ hB k hk1 hsmooth_k
    have hcard_le : (pellPow d (x₁, y₁) k).2.primeFactors.card ≤ B + 1 :=
      primeFactors_card_le_of_isSmooth hsmooth_k
    have hk_le : k ≤ K := by
      have hprod : k.primeFactorsList.prod = k := Nat.prod_primeFactorsList (by omega)
      have hlist : ∀ l : List ℕ, (∀ q ∈ l, q ≤ 2 * B) → l.prod ≤ (2 * B) ^ l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro hl
          rw [List.prod_cons, List.length_cons, pow_succ']
          exact Nat.mul_le_mul (hl a (by simp)) (ih (fun q hq => hl q (by simp [hq])))
      rw [← hprod]
      calc k.primeFactorsList.prod
          ≤ (2 * B) ^ k.primeFactorsList.length := hlist k.primeFactorsList hprimes
        _ ≤ (2 * B) ^ (B + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨k, Finset.mem_range.mpr (by omega), hy_eq.symm⟩
  · have hemp : {y : ℕ | 1 ≤ y ∧ (∃ x, IsPell d x y) ∧ IsSmooth B y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hy1, ⟨x, hxy⟩, _⟩
      exact hne ⟨x, y, hy1, hxy⟩
    rw [hemp]
    exact Set.finite_empty

end Helpers

/-- Pólya [Po18] proved that $F(n)\to\infty$ as $n\to\infty$. -/
theorem erdos_368.variants.tendsto : Tendsto F atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B₀
  set B := max B₀ 2
  have hB : 2 ≤ B := le_max_right B₀ 2
  -- Show the set of `n ≥ 1` with `F n ≤ B` is finite.
  set S : Set ℕ := {n : ℕ | 1 ≤ n ∧ F n ≤ B}
  have hS_fin : S.Finite := by
    -- Every `d` in `4 * n * (n + 1) = d * y^2` is squarefree and `B`-smooth, so `d ≤ ∏_{p ≤ B} p`.
    set Pprod := ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p
    have hD_fin : (Finset.Icc 2 Pprod : Set ℕ).Finite := Finset.finite_toSet _
    have hU_fin : (⋃ d ∈ (Finset.Icc 2 Pprod : Set ℕ),
        (fun y => (d, y)) '' {y : ℕ | 1 ≤ y ∧ (∃ x, IsPell d x y) ∧ IsSmooth B y}).Finite := by
      refine hD_fin.biUnion fun d hd => ?_
      have hd2 : 2 ≤ d := (Finset.mem_Icc.mp (Finset.mem_coe.mp hd)).1
      exact (finite_smooth_pell_y d B hd2 hB).image _
    -- Map `S` injectively into this finite set of `(d, y)` pairs.
    have hmap : ∀ n ∈ S, ∃ p ∈ (⋃ d ∈ (Finset.Icc 2 Pprod : Set ℕ),
        (fun y => (d, y)) '' {y : ℕ | 1 ≤ y ∧ (∃ x, IsPell d x y) ∧ IsSmooth B y}),
        (2 * n + 1) ^ 2 = p.1 * p.2 ^ 2 + 1 := by
      rintro n ⟨hn1, hFn⟩
      have hm_ne : 4 * n * (n + 1) ≠ 0 := by positivity
      obtain ⟨d, y, hsqf, hmeq, hd_dvd, hy_dvd⟩ := exists_squarefree_mul_sq hm_ne
      have hm_smooth : IsSmooth B (4 * n * (n + 1)) := by
        intro p hp hpdvd
        rcases hp.dvd_mul.mp (by rwa [mul_assoc] at hpdvd) with hp4 | hpn
        · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) (by norm_num; exact hp4)
          have := Nat.le_of_dvd (by norm_num) hp2
          omega
        · have hle : p ≤ (n * (n + 1)).maxPrimeFac :=
            Nat.le_maxPrimeFac (by positivity) hp hpn
          exact hle.trans hFn
      have hd_smooth : IsSmooth B d := isSmooth_of_dvd hm_smooth hd_dvd
      have hy_smooth : IsSmooth B y := isSmooth_of_dvd hm_smooth hy_dvd
      have hx_pell : IsPell d (2 * n + 1) y := by
        unfold IsPell
        have : (2 * n + 1) ^ 2 = 4 * n * (n + 1) + 1 := by ring
        rw [this, hmeq]
      have hy_pos : 1 ≤ y := by
        by_contra h0
        have hy0 : y = 0 := by omega
        rw [hy0] at hmeq
        simp at hmeq
        omega
      have hd_ge2 : 2 ≤ d := by
        by_contra hlt
        interval_cases d
        · rw [zero_mul] at hmeq; exact hm_ne hmeq
        · unfold IsPell at hx_pell
          rw [one_mul] at hx_pell
          have hylt : y < 2 * n + 1 := by
            by_contra h; push Not at h
            have := Nat.pow_le_pow_left h 2
            omega
          have hsq_le : (y + 1) ^ 2 ≤ (2 * n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          nlinarith
      have hd_le : d ≤ Pprod := by
        have hd_ne : d ≠ 0 := by omega
        have hprod : ∏ p ∈ d.factorization.support, p ^ d.factorization p = d := by
          simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hd_ne
        have hsub : d.factorization.support ⊆ (Finset.range (B + 1)).filter Nat.Prime := by
          intro p hp
          have ⟨hp_prime, hpdvd, _⟩ := Nat.mem_primeFactors.mp (Nat.support_factorization d ▸ hp)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hd_smooth p hp_prime hpdvd; omega), hp_prime⟩
        have hfac1 : ∀ p ∈ d.factorization.support, d.factorization p = 1 := by
          intro p hp
          have ⟨hp_prime, hpdvd, _⟩ := Nat.mem_primeFactors.mp (Nat.support_factorization d ▸ hp)
          have hpos : 1 ≤ d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
          have hlt2 : d.factorization p < 2 := by
            by_contra hge2
            have hsq : p ^ 2 ∣ d := (hp_prime.pow_dvd_iff_le_factorization hd_ne).mpr (by omega)
            exact (Nat.squarefree_iff_prime_squarefree.mp hsqf) p hp_prime (by simpa [sq] using hsq)
          omega
        calc d = ∏ p ∈ d.factorization.support, p ^ d.factorization p := hprod.symm
          _ = ∏ p ∈ d.factorization.support, p :=
              Finset.prod_congr rfl fun p hp => by rw [hfac1 p hp, pow_one]
          _ ≤ Pprod := Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
              (Finset.mem_filter.mp hp).2.pos
      refine ⟨(d, y), Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hd_ge2, hd_le⟩))
        ⟨y, ⟨hy_pos, ⟨2 * n + 1, hx_pell⟩, hy_smooth⟩, rfl⟩, hx_pell⟩
    -- Project each `(d, y)` to `Nat.sqrt (d * y^2 + 1) / 2` to recover `n`.
    refine (hU_fin.image (fun p : ℕ × ℕ => Nat.sqrt (p.1 * p.2 ^ 2 + 1) / 2)).subset ?_
    intro n hn
    obtain ⟨p, hpU, hpeq⟩ := hmap n hn
    refine ⟨p, hpU, ?_⟩
    dsimp only
    rw [← hpeq, sq, Nat.sqrt_eq]
    omega
  obtain ⟨N, hN⟩ := hS_fin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnot : n ∉ S := fun hmem => by
    have := hN hmem
    omega
  have hgt : B < F n := by
    by_contra hle
    exact hnot ⟨by omega, by omega⟩
  have hB0 : B₀ ≤ B := le_max_left B₀ 2
  omega

end Erdos368
