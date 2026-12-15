import OWSelberg
import OWMatching

/-! Sifting prime tuples outside the prime divisors of shift differences. -/

namespace Ostmann
open Finset Real

def badPrimes (T : Finset ℤ) : Finset ℕ :=
  (T ×ˢ T).biUnion fun uv => (uv.1 - uv.2).natAbs.primeFactors

private def forbidden (T : Finset ℤ) (p : ℕ) : Finset ℤ :=
  T.image fun h => (-h) % (p : ℤ)

private theorem forbidden_card (T : Finset ℤ) (p : ℕ) (hp : p.Prime)
    (hgood : p ∉ badPrimes T) : (forbidden T p).card = T.card := by
  apply card_image_of_injOn
  intro u hu v hv huv
  by_contra hne
  have hd : (p : ℤ) ∣ u - v := by
    rw [show u - v = -v - -u by omega]
    exact Int.modEq_iff_dvd.mp huv
  apply hgood
  exact mem_biUnion.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, Nat.mem_primeFactors.mpr
    ⟨hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)⟩⟩

/-- A prime tuple that hits a forbidden class has `n + h = p` for some shift and
sieving prime. The image of the pairs counts every such exception. -/
private theorem tuple_count (I T : Finset ℤ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    (tuples I T).card ≤ (I.filter fun n => ∀ p ∈ P, n % (p : ℤ) ∉ forbidden T p).card +
      T.card * P.card := by
  let E := (T ×ˢ P).image fun z => (z.2 : ℤ) - z.1
  have hE : E.card ≤ T.card * P.card := card_image_le.trans_eq (card_product _ _)
  refine (card_le_card_sdiff_add_card (t := E)).trans (Nat.add_le_add (card_le_card ?_) hE)
  intro n hn
  obtain ⟨ht, hne⟩ := mem_sdiff.mp hn
  obtain ⟨hnI, hprime⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hnI, ?_⟩
  intro p hpP hit
  obtain ⟨h, hh, hmod⟩ := mem_image.mp hit
  apply hne
  refine mem_image.mpr ⟨(h, p), mem_product.mpr ⟨hh, hpP⟩, ?_⟩
  change (p : ℤ) - h = n
  have hq := hprime h hh
  have hpos := hq.pos
  have hd : (p : ℤ) ∣ n - -h := Int.modEq_iff_dvd.mp hmod
  rw [sub_neg_eq_add, ← Int.toNat_of_nonneg (show 0 ≤ n + h by omega),
    Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (hp p hpP) hq] at hd
  omega

theorem raw_tuples (a : ℤ) (m : ℕ) (T : Finset ℤ) (P : Finset ℕ) (R Z : ℝ)
    (hR : 1 < R) (hZ : 0 ≤ Z)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ T.card < p ∧ p ∉ badPrimes T ∧ (p : ℝ) ≤ Z)
    (hm : (∑ p ∈ P, ((T.card : ℝ) / p) * log p) ≤ log R / 2) :
    ((tuples (Ico a (a + (m : ℤ))) T).card : ℝ) ≤
      2 * m * (∏ p ∈ P, (1 - (T.card : ℝ) / p)) + 10 * R ^ 10 + (T.card : ℝ) * Z := by
  have prime (p : ℕ) (h : p ∈ P) := (hp p h).1
  have hc : (P.card : ℝ) ≤ Z := by
    have hsub : P ⊆ Ioc 0 ⌊Z⌋₊ := fun p h =>
      mem_Ioc.mpr ⟨(prime p h).pos, Nat.le_floor (hp p h).2.2.2⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hZ)
  have hr (p : ℕ) (h : p ∈ P) (v : ℤ) (hv : v ∈ forbidden T p) :
      0 ≤ v ∧ v < (p : ℤ) := by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    have hpos := Int.natCast_pos.mpr (prime p h).pos
    exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
  have hsift := sift_bound a m P T.card (forbidden T) R hR prime (fun p h => (hp p h).2.1)
    (fun p h => forbidden_card T p (prime p h) (hp p h).2.2.1) hr hm
  have hcount := (Nat.cast_le (α := ℝ)).mpr (tuple_count (Ico a (a + (m : ℤ))) T P prime)
  rw [Nat.cast_add, Nat.cast_mul] at hcount
  exact hcount.trans (add_le_add hsift (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)))

end Ostmann
