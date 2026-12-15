import Markov
import CRTCount
import DivisorBound

/-! A finite Selberg upper bound for forbidden classes in a translated interval. -/

namespace Ostmann
open Real Finset TwoSieve

private def residueHits (P : Finset ℕ) (W : ℕ → Finset ℤ) (n : ℤ) : Finset ℕ :=
  P.filter fun p => n % (p : ℤ) ∈ W p

private theorem residue_error (a : ℤ) (m : ℕ) (P d : Finset ℕ) (hd : d ⊆ P)
    (s : ℕ) (W : ℕ → Finset ℤ) (hp : ∀ p ∈ d, Nat.Prime p)
    (hw : ∀ p ∈ d, (W p).card = s)
    (hr : ∀ p ∈ d, ∀ v ∈ W p, 0 ≤ v ∧ v < (p : ℤ)) :
    |intersectionMass (Ico a (a + m)) (fun _ => 1) (residueHits P W) d -
      (m : ℝ) * density (fun p => (s : ℝ) / p) d| ≤ ∏ _p ∈ d, (s : ℝ) := by
  have hits (n : ℤ) : d ⊆ residueHits P W n ↔ ∀ p ∈ d, n % (p : ℤ) ∈ W p :=
    ⟨fun h _ hpd => (mem_filter.mp (h hpd)).2,
      fun h p hpd => mem_filter.mpr ⟨hd hpd, h p hpd⟩⟩
  have hcount := crt_count_product a m d hp W hr
  rw [prod_div_distrib, show (∏ p ∈ d, ((W p).card : ℝ)) = ∏ _p ∈ d, (s : ℝ) from
    prod_congr rfl fun p h => by rw [hw p h]] at hcount
  unfold intersectionMass density
  simp_rw [hits]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, prod_div_distrib]
  exact hcount

/-- A modulus of size `D` costs at most `D³`, including the Selberg multiplicity. -/
private theorem remainder_bound (P : Finset ℕ) (s : ℕ) (R : ℝ) (hR : 1 < R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, s < p)
    (r : Finset ℕ → ℝ) (hr : ∀ d ⊆ P, |r d| ≤ ∏ _p ∈ d, (s : ℝ)) :
    remainder (moduli P (R ^ 2)) r ≤ R ^ 8 := by
  have hcard := prime_family_card_le (R ^ 2) (one_le_pow₀ hR.le) (moduli P (R ^ 2))
    (fun _ hd p h => hp p ((mem_moduli.mp hd).1 h)) (fun _ hd => (mem_moduli.mp hd).2)
  calc
    _ ≤ ∑ _d ∈ moduli P (R ^ 2), (R ^ 2) ^ 3 := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hsub, hsize⟩ := mem_moduli.mp hd
      refine (mul_le_mul_of_nonneg_left (hr d hsub) (by positivity : 0 ≤ (3 : ℝ) ^ d.card)).trans ?_
      refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg fun _ _ => Nat.cast_nonneg _) hsize.le 3)
      rw [← prod_const, ← prod_mul_distrib, ← prod_pow]
      refine prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro p hpd
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p (hsub hpd)).two_le
      have hsp : (s : ℝ) ≤ p := by exact_mod_cast (hs p (hsub hpd)).le
      rw [pow_succ]
      exact mul_le_mul (by nlinarith only [hp2]) hsp (Nat.cast_nonneg _) (sq_nonneg _)
    _ = ((moduli P (R ^ 2)).card : ℝ) * (R ^ 2) ^ 3 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ R ^ 2 * (R ^ 2) ^ 3 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = R ^ 8 := by ring

private theorem main_term_bound (P : Finset ℕ) (g : ℕ → ℝ) (m : ℕ) (R : ℝ)
    (hR : 1 < R) (hp : ∀ p ∈ P, 1 ≤ p) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hm : (∑ p ∈ P, g p * log p) ≤ log R / 2) :
    (m : ℝ) / normalizer (moduli P R) g ≤ 2 * m * V P g := by
  have hhalf : (∑ p ∈ P, g p * log p) / log R ≤ 1 / 2 :=
    (div_le_iff₀ (log_pos hR)).mpr (hm.trans_eq (by ring))
  have hmass : 1 ≤ 2 * (V P g * normalizer (moduli P R) g) := by
    linarith only [hhalf, markov_lower P g hp hg R hR]
  have h0 : ∅ ∈ moduli P R := mem_moduli.mpr ⟨empty_subset _, by simpa using hR⟩
  have hn := normalizer_ge_one (moduli P R) g h0 fun _ hd p h => hg p ((mem_moduli.mp hd).1 h)
  rw [div_le_iff₀ (zero_lt_one.trans_le hn)]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg m) hmass).trans_eq (by ring)

theorem sift_bound (a : ℤ) (m : ℕ) (P : Finset ℕ) (s : ℕ) (W : ℕ → Finset ℤ) (R : ℝ)
    (hR : 1 < R) (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, s < p)
    (hw : ∀ p ∈ P, (W p).card = s)
    (hr : ∀ p ∈ P, ∀ v ∈ W p, 0 ≤ v ∧ v < (p : ℤ))
    (hm : (∑ p ∈ P, ((s : ℝ) / p) * log p) ≤ log R / 2) :
    (((Ico a (a + (m : ℤ))).filter (fun n => ∀ p ∈ P, n % (p : ℤ) ∉ W p)).card : ℝ) ≤
      2 * m * (∏ p ∈ P, (1 - (s : ℝ) / p)) + 10 * R ^ 10 := by
  let g := fun p : ℕ => (s : ℝ) / p
  have hp1 (p : ℕ) (h : p ∈ P) : 1 ≤ p := (hp p h).one_le
  have hg (p : ℕ) (h : p ∈ P) : 0 ≤ g p ∧ g p < 1 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hp p h).pos
    exact ⟨div_nonneg (Nat.cast_nonneg _) hp0.le, (div_lt_one hp0).mpr (Nat.cast_lt.mpr (hs p h))⟩
  have sieve := upper_at_level (Ico a (a + (m : ℤ))) (fun _ => 1) (residueHits P W)
    (fun _ _ => zero_le_one) P hp1 g hg m R hR
  have survives (n : ℤ) : Disjoint P (residueHits P W n) ↔
      ∀ p ∈ P, n % (p : ℤ) ∉ W p := by
    rw [disjoint_left]
    exact ⟨fun h _ hP hbad => h hP (mem_filter.mpr ⟨hP, hbad⟩),
      fun h p hP hit => h p hP (mem_filter.mp hit).2⟩
  unfold survivors at sieve
  simp_rw [survives] at sieve
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at sieve
  refine sieve.trans (add_le_add (main_term_bound P g m R hR hp1 hg hm) ?_)
  refine (remainder_bound P s R hR hp hs _ ?_).trans ?_
  · intro d hd
    exact residue_error a m P d hd s W (fun p h => hp p (hd h))
      (fun p h => hw p (hd h)) (fun p h => hr p (hd h))
  · exact (pow_le_pow_right₀ hR.le (by decide : 8 ≤ 10)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

end Ostmann
