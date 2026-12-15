import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.SymmDiff
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Nat.Prime.Basic

/-! Greedy matching with a star of distinct primes as the obstruction. -/

namespace Ostmann
open Finset
open scoped Pointwise symmDiff

def tuples (I T : Finset ℤ) : Finset ℤ :=
  I.filter fun n => ∀ h ∈ T, (n + h).toNat.Prime

def occurrences (I : Finset ℤ) (s : ℕ) (F : Finset (Finset ℤ)) : Finset ℤ :=
  (F.filter fun T => T.card = s).biUnion (tuples I)

def pairs (A E : Finset ℤ) : Finset (Finset ℤ) :=
  (A ×ˢ E).image fun z => {0, z.2 - z.1}

def shifts (A E : Finset ℤ) (a : ℤ) : Finset ℤ :=
  (A ×ˢ E ×ˢ E).image fun z => z.2.1 - a + z.1 - z.2.2

def stars (A E : Finset ℤ) : Finset (Finset ℤ) :=
  A.biUnion fun a => ((shifts A E a).powersetCard (E.card - 1)).image (insert 0)

theorem pairs_card (A E : Finset ℤ) : (pairs A E).card ≤ A.card * E.card :=
  card_image_le.trans_eq (card_product _ _)

theorem stars_card (A E : Finset ℤ) (hE : 2 ≤ E.card) :
    (stars A E).card ≤ (A.card * E.card ^ 2) ^ E.card := by
  have sh (a : ℤ) : (shifts A E a).card ≤ A.card * E.card ^ 2 := by
    unfold shifts
    apply card_image_le.trans
    simp only [card_product, sq, le_refl]
  have pos : 0 < E.card ^ 2 := Nat.pow_pos (by omega)
  calc
    _ ≤ A.card * (A.card * E.card ^ 2) ^ (E.card - 1) := by
      refine card_biUnion_le_card_mul _ _ _ fun a _ => card_image_le.trans ?_
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (sh a) _)
    _ ≤ (A.card * E.card ^ 2) * (A.card * E.card ^ 2) ^ (E.card - 1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos)
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]

private def Assignment (A E : Finset ℤ) (q y : ℤ) : Prop :=
  y = q ∨ (¬y.toNat.Prime ∧ ∃ u ∈ A, ∃ v ∈ E, y = q - u + v)

/-- All occupied endpoints give distinct earlier assignments. Their differences
from the new prime fit into one pool determined by the new representation. -/
private theorem occupied {I A E S : Finset ℤ} {p a : ℤ} {f : ℤ → ℤ}
    (hE : 2 ≤ E.card) (hp : p ∈ I) (hpp : p.toNat.Prime) (ha : a ∈ A)
    (hnew : p ∉ S) (hS : ∀ q ∈ S, q.toNat.Prime ∧ Assignment A E q (f q))
    (hfree : ∀ e ∈ E.erase a, ¬(p - a + e).toNat.Prime)
    (hfull : ∀ e ∈ E.erase a, p - a + e ∈ S.image f) :
    p ∈ occurrences I E.card (stars A E) := by
  let Q := S.filter fun q => q - p ∈ shifts A E a
  have sub : (E.erase a).image (fun e => p - a + e) ⊆ Q.image f := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    obtain ⟨q, hq, eq⟩ := mem_image.mp (hfull e he)
    refine mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, ?_⟩, eq⟩
    rcases (hS q hq).2 with h | ⟨_, u, hu, v, hv, h⟩
    · exact False.elim (hfree e he (by rw [← eq, h]; exact (hS q hq).1))
    · refine mem_image.mpr ⟨(u, e, v), mem_product.mpr
        ⟨hu, mem_product.mpr ⟨(mem_erase.mp he).2, hv⟩⟩, ?_⟩
      change e - a + u - v = q - p
      omega
  have size := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ (add_right_injective (p - a))] at size
  obtain ⟨U, hU, hc⟩ := exists_subset_card_eq (pred_card_le_card_erase.trans size)
  let T := U.image fun q => q - p
  have mem {q : ℤ} (h : q ∈ U) := mem_filter.mp (hU h)
  have ht : T ⊆ shifts A E a := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    exact (mem hq).2
  have ct : T.card = E.card - 1 :=
    (card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)).trans hc
  have nz : 0 ∉ T := by
    intro h
    obtain ⟨q, hq, eq⟩ := mem_image.mp h
    exact hnew (sub_eq_zero.mp eq ▸ (mem hq).1)
  refine mem_biUnion.mpr ⟨insert 0 T, mem_filter.mpr ⟨?_, ?_⟩, mem_filter.mpr ⟨hp, ?_⟩⟩
  · exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr
      ⟨T, mem_powersetCard.mpr ⟨ht, ct⟩, rfl⟩⟩
  · rw [card_insert_of_notMem nz, ct, Nat.sub_add_cancel (by omega)]
  · intro h hh
    rcases mem_insert.mp hh with rfl | ht'
    · simpa using hpp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht'
    rw [show p + (q - p) = q by omega]
    exact (hS q (mem hq).1).1

private theorem greedy {S D : Finset ℤ} {R : ℤ → ℤ → Prop}
    (step : ∀ p ∈ S, ∀ U ⊆ S, p ∉ U → ∀ f : ℤ → ℤ, (∀ q ∈ U, R q (f q)) →
      ∃ y ∈ D, R p y ∧ y ∉ U.image f) : S.card ≤ D.card := by
  suffices ∀ U ⊆ S, ∃ f : ℤ → ℤ, Set.InjOn f U ∧ ∀ q ∈ U, f q ∈ D ∧ R q (f q) by
    obtain ⟨f, hi, hf⟩ := this S (Subset.refl _)
    exact card_le_card_of_injOn f (fun q hq => (hf q hq).1) hi
  intro U
  induction U using Finset.induction_on with
  | empty => exact fun _ => ⟨id, by simp⟩
  | @insert p U hp ih =>
    intro h
    obtain ⟨hpS, hu⟩ := insert_subset_iff.mp h
    obtain ⟨f, hi, hf⟩ := ih hu
    obtain ⟨y, hy, hr, hnew⟩ := step p hpS U hu hp f (fun q hq => (hf q hq).2)
    let g : ℤ → ℤ := fun q => if q = p then y else f q
    have eq (q : ℤ) (hq : q ∈ U) : g q = f q :=
      ite_eq_right (show q ≠ p from fun e => hp (e ▸ hq))
    have gy : g p = y := ite_eq_left rfl
    refine ⟨g, ?_, ?_⟩
    · rw [coe_insert, Set.injOn_insert (show p ∉ (U : Set ℤ) from hp)]
      constructor
      · intro q hq z hz he
        rw [eq q hq, eq z hz] at he
        exact hi hq hz he
      · rintro ⟨q, hq, he⟩
        rw [eq q hq, gy] at he
        exact hnew (mem_image.mpr ⟨q, hq, he⟩)
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq'
      · rw [gy]
        exact ⟨hy, hr⟩
      · rw [eq q hq']
        exact hf q hq'

/-- A finite comparison for any two nested windows satisfying the endpoint
condition. A missing prime pays for itself, a covered prime for a nonprime. -/
theorem match_count (A E I J D : Finset ℤ) (B : Set ℤ)
    (hE : 2 ≤ E.card) (he : E ⊆ A) (hJI : J ⊆ I)
    (hmove : ∀ p ∈ J, ∀ a ∈ A, ∀ e ∈ E, p - a + e ∈ I)
    (hD : ∀ n, n ∈ D ↔ n ∈ I ∧ n ∈ (((A : Set ℤ) + B) ∆ {z : ℤ | z.toNat.Prime})) :
    (J.filter fun p => p.toNat.Prime).card ≤ D.card +
      ((occurrences I 2 (pairs A E)).card + (occurrences I E.card (stars A E)).card) := by
  let X := occurrences I 2 (pairs A E)
  let Y := occurrences I E.card (stars A E)
  let S := (J.filter fun p => p.toNat.Prime) \ (X ∪ Y)
  refine card_le_card_sdiff_add_card.trans (Nat.add_le_add
    (greedy (S := S) (R := Assignment A E) ?_) (card_union_le X Y))
  intro p hp U hU hnew f hf
  obtain ⟨hpJ, hpp⟩ := mem_filter.mp (mem_sdiff.mp hp).1
  have hpI := hJI hpJ
  have hx := (mem_sdiff.mp hp).2
  have spec (q : ℤ) (hq : q ∈ U) : q.toNat.Prime ∧ Assignment A E q (f q) :=
    ⟨(mem_filter.mp (mem_sdiff.mp (hU hq)).1).2, hf q hq⟩
  by_cases cov : p ∈ (A : Set ℤ) + B
  · obtain ⟨a, ha, b, hb, eq⟩ := Set.mem_add.mp cov
    have free (e : ℤ) (h : e ∈ E.erase a) : ¬(p - a + e).toNat.Prime := by
      intro hpr
      obtain ⟨hne, hmem⟩ := mem_erase.mp h
      apply hx
      refine mem_union_left _ (mem_biUnion.mpr ⟨{0, e - a}, mem_filter.mpr
        ⟨mem_image.mpr ⟨(a, e), mem_product.mpr ⟨ha, hmem⟩, rfl⟩, ?_⟩,
        mem_filter.mpr ⟨hpI, ?_⟩⟩)
      · rw [card_insert_of_notMem (by simp; omega), card_singleton]
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · simpa using hpp
        rw [mem_singleton.mp hz', show p + (e - a) = p - a + e by omega]
        exact hpr
    have vacant : ∃ e ∈ E.erase a, p - a + e ∉ U.image f := by
      by_contra! full
      exact hx (mem_union_right _ (occupied hE hpI hpp ha hnew spec free full))
    obtain ⟨e, h, hv⟩ := vacant
    have he' := (mem_erase.mp h).2
    refine ⟨p - a + e, (hD _).mpr ⟨hmove p hpJ a ha e he', ?_⟩,
      .inr ⟨free e h, a, ha, e, he', rfl⟩, hv⟩
    exact Set.mem_symmDiff.mpr (.inl ⟨Set.mem_add.mpr ⟨e, he he', b, hb, by omega⟩, free e h⟩)
  · refine ⟨p, (hD _).mpr ⟨hpI, Set.mem_symmDiff.mpr (.inr ⟨hpp, cov⟩)⟩, .inl rfl, ?_⟩
    intro h
    obtain ⟨q, hq, eq⟩ := mem_image.mp h
    rcases hf q hq with heq | hnp
    · exact hnew (show q = p by omega ▸ hq)
    · exact hnp.1 (eq.symm ▸ hpp)

end Ostmann
