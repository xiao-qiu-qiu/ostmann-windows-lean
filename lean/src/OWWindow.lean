import OWMatching
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer from prime tuples to real half-open windows. -/

namespace Ostmann
open Finset
open scoped Pointwise symmDiff

noncomputable def window (x y : ℝ) : Finset ℤ := Ioc ⌊x⌋ ⌊y⌋

theorem mem_window {x y : ℝ} {n : ℤ} :
    n ∈ window x y ↔ (n : ℝ) ∈ Set.Ioc x y := by
  rw [window, mem_Ioc, Int.floor_lt, Int.le_floor, Set.mem_Ioc]

private theorem intersection_card (x y : ℝ) (S : Set ℤ) [DecidablePred (· ∈ S)] :
    (S ∩ {n : ℤ | (n : ℝ) ∈ Set.Ioc x y}).ncard =
      ((window x y).filter fun n => n ∈ S).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_window, and_comm]

private theorem count_records {I : Finset ℤ} {s N : ℕ} {K H : ℝ} {F : Finset (Finset ℤ)}
    (hK : 0 ≤ K) (hc : F.card ≤ N)
    (hF : ∀ T ∈ F, ∀ h ∈ T, |(h : ℝ)| ≤ H)
    (hb : ∀ T : Finset ℤ, T.card = s → (∀ h ∈ T, |(h : ℝ)| ≤ H) →
      ((tuples I T).card : ℝ) ≤ K) :
    ((occurrences I s F).card : ℝ) ≤ (N : ℝ) * K := by
  let G := F.filter fun T => T.card = s
  calc
    _ ≤ ((∑ T ∈ G, (tuples I T).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _T ∈ G, K := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun T hT => hb T (mem_filter.mp hT).2 (hF T (mem_filter.mp hT).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le _ _).trans hc)) hK

private theorem record_bounds {A E : Finset ℤ} {M H : ℝ} (hE : E ⊆ A)
    (hd : ∀ a ∈ A, ∀ b ∈ A, |(a : ℝ) - b| ≤ M) (hM : 0 ≤ M) (hm : M ≤ H / 2) :
    (∀ T ∈ pairs A E, ∀ h ∈ T, |(h : ℝ)| ≤ H) ∧
    (∀ T ∈ stars A E, ∀ h ∈ T, |(h : ℝ)| ≤ H) := by
  have hz : |((0 : ℤ) : ℝ)| ≤ H := by simpa using (show 0 ≤ H by linarith)
  constructor
  · intro T hT h hh
    obtain ⟨⟨a, e⟩, hae, rfl⟩ := mem_image.mp hT
    obtain ⟨ha, he⟩ := mem_product.mp hae
    rcases mem_insert.mp hh with rfl | h'
    · exact hz
    rw [mem_singleton.mp h', Int.cast_sub]
    exact (hd e (hE he) a ha).trans (by linarith)
  · intro T hT h hh
    obtain ⟨a, ha, hT'⟩ := mem_biUnion.mp hT
    obtain ⟨U, hu, rfl⟩ := mem_image.mp hT'
    rcases mem_insert.mp hh with rfl | h'
    · exact hz
    obtain ⟨⟨u, e, v⟩, ht, rfl⟩ := mem_image.mp ((mem_powersetCard.mp hu).1 h')
    obtain ⟨hu', hev⟩ := mem_product.mp ht
    obtain ⟨he, hv⟩ := mem_product.mp hev
    change |((e - a + u - v : ℤ) : ℝ)| ≤ H
    push_cast
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans ((add_le_add (hd e (hE he) a ha)
      (hd u hu' v (hE hv))).trans (by linarith))

theorem window_comparison (x H : ℝ) (A B : Set ℤ) (hA : A.Finite)
    (hM : ((sSup A - sInf A : ℤ) : ℝ) ≤ H / 2) (t : ℕ) (ht : 2 ≤ t) (hta : t ≤ A.ncard)
    (K : ℕ → ℝ) (hK : ∀ s, 2 ≤ s → s ≤ t → 0 ≤ K s)
    (hb : ∀ (s : ℕ), 2 ≤ s → s ≤ t → ∀ T : Finset ℤ, T.card = s →
      (∀ h ∈ T, |(h : ℝ)| ≤ H) → ((tuples (window x (x + H)) T).card : ℝ) ≤ K s) :
    let M : ℝ := ((sSup A - sInf A : ℤ) : ℝ)
    (({n : ℤ | n.toNat.Prime} ∩ {n : ℤ | (n : ℝ) ∈ Set.Ioc (x + M) (x + H - M)}).ncard : ℝ)
      ≤ ((((A + B) ∆ {n : ℤ | n.toNat.Prime}) ∩
        {n : ℤ | (n : ℝ) ∈ Set.Ioc x (x + H)}).ncard : ℝ) +
        ((A.ncard : ℝ) * t * K 2 + ((A.ncard : ℝ) * (t : ℝ)^2)^t * K t) := by
  classical
  intro M
  let I := window x (x + H)
  let J := window (x + M) (x + H - M)
  let D := I.filter fun n => n ∈ ((A + B) ∆ {z : ℤ | z.toNat.Prime})
  let F := hA.toFinset
  have cf : F.card = A.ncard := (Set.ncard_eq_toFinset_card A hA).symm
  have hF : (F : Set ℤ) = A := hA.coe_toFinset
  obtain ⟨E, he, ce⟩ := exists_subset_card_eq (hta.trans_eq cf.symm)
  have hE : 2 ≤ E.card := ht.trans_eq ce.symm
  have hd (a : ℤ) (ha : a ∈ F) (b : ℤ) (hb' : b ∈ F) : |(a : ℝ) - b| ≤ M := by
    have ha' := hA.mem_toFinset.mp ha
    have hb'' := hA.mem_toFinset.mp hb'
    have ab : a - b ≤ sSup A - sInf A :=
      sub_le_sub (le_csSup hA.bddAbove ha') (csInf_le hA.bddBelow hb'')
    have ba : b - a ≤ sSup A - sInf A :=
      sub_le_sub (le_csSup hA.bddAbove hb'') (csInf_le hA.bddBelow ha')
    rw [abs_sub_le_iff]
    unfold M
    exact ⟨by exact_mod_cast ab, by exact_mod_cast ba⟩
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < F.card by omega)
  have hm : 0 ≤ M := (abs_nonneg _).trans (hd a ha a ha)
  have hJI : J ⊆ I := by
    intro p hp
    obtain ⟨hl, hr⟩ := mem_window.mp hp
    exact mem_window.mpr ⟨by linarith, by linarith⟩
  have move (p : ℤ) (hp : p ∈ J) (u : ℤ) (hu : u ∈ F) (e : ℤ) (hee : e ∈ E) :
      p - u + e ∈ I := by
    obtain ⟨hl, hr⟩ := mem_window.mp hp
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hd u hu e (he hee))
    rw [mem_window, Set.mem_Ioc]
    push_cast
    constructor <;> linarith
  have cmp := match_count F E I J D B hE he hJI move (fun n => by rw [hF]; exact mem_filter)
  obtain ⟨hp, hs⟩ := record_bounds he hd hm hM
  have cp := count_records (hK 2 le_rfl ht) (pairs_card F E) hp (hb 2 le_rfl ht)
  have cs := count_records (hK t ht le_rfl) (stars_card F E hE) hs (hb t ht le_rfl)
  rw [ce] at cmp cp cs
  rw [intersection_card, intersection_card]
  have cmp' := Nat.cast_le (α := ℝ) |>.mpr cmp
  rw [Nat.cast_add, Nat.cast_add] at cmp'
  refine cmp'.trans (add_le_add le_rfl ?_)
  rw [← cf]
  push_cast at cp cs
  exact add_le_add cp cs

end Ostmann
