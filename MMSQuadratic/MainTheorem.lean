/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MMSQuadratic.Averaging
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Proof of the Quadratic Manickam-Miklos-Singhi Theorem (`n >= 8 * k ^ 2`)

Completes Theorem 1.4 of Chowdhury, Sarkis, and Shahriari (*J. Combin. Theory Ser. A* 128 (2014),
84-103), establishing `(n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x` whenever `1 ≤ k`,
`8 * k ^ 2 ≤ n`, and `∑ i, x i = 0`, together with the star characterization of equality.
-/

open Finset

namespace ManickamMiklosSinghiConjecture

/-! ### 1. Permutation Invariance and Antitone Reduction -/

/-- `nonnegSubsetCount` is invariant under permuting indices of `Fin n`. -/
lemma nonnegSubsetCount_comp_perm {n k : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    nonnegSubsetCount n k (x ∘ σ) = nonnegSubsetCount n k x := by
  unfold nonnegSubsetCount
  refine Finset.card_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hSnn⟩
    rcases Finset.mem_powersetCard.mp hSp with ⟨_, hSc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_map, hSc]
    · rw [Finset.sum_map]
      exact hSnn
  · intro S₁ _ S₂ _ heq
    exact Finset.map_injective σ.toEmbedding heq
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTp, hTnn⟩
    rcases Finset.mem_powersetCard.mp hTp with ⟨_, hTc⟩
    refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_map, hTc]
      · rw [Finset.sum_map]
        simpa [Function.comp_apply] using hTnn
    · ext z
      simp

/-! ### 2. Separating-Pivot Maximality of `A` and `C` for Antitone Weights -/

/-- Separating-pivot inequality: if `S, A ⊆ U` have equal cardinality and some threshold `p : ℝ`
satisfies `∀ s ∈ S \ A, x s ≤ p` and `∀ a ∈ A \ S, p ≤ x a`, then `∑ i ∈ S, x i ≤ ∑ i ∈ A, x i`. -/
lemma sum_le_sum_of_card_eq_of_pivot {α : Type*} [DecidableEq α] {S A : Finset α}
    (hcard : S.card = A.card) (x : α → ℝ) (p : ℝ)
    (hSA : ∀ s ∈ S \ A, x s ≤ p) (hAS : ∀ a ∈ A \ S, p ≤ x a) :
    ∑ i ∈ S, x i ≤ ∑ i ∈ A, x i := by
  have hc_eq : (S \ A).card = (A \ S).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm, hcard]
  have hsum_SA : ∑ s ∈ S \ A, x s ≤ (S \ A).card • p :=
    (Finset.sum_le_sum hSA).trans (by rw [Finset.sum_const])
  have hsum_AS : (A \ S).card • p ≤ ∑ a ∈ A \ S, x a :=
    (by rw [Finset.sum_const] : (A \ S).card • p = ∑ _a ∈ A \ S, p).trans_le (Finset.sum_le_sum hAS)
  have hsplitS : ∑ i ∈ S, x i = ∑ i ∈ S \ A, x i + ∑ i ∈ S ∩ A, x i := by
    conv_lhs => rw [← Finset.sdiff_union_inter S A]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter S A)
  have hsplitA : ∑ i ∈ A, x i = ∑ i ∈ A \ S, x i + ∑ i ∈ A ∩ S, x i := by
    conv_lhs => rw [← Finset.sdiff_union_inter A S]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter A S)
  have hinter : ∑ i ∈ S ∩ A, x i = ∑ i ∈ A ∩ S, x i := by rw [Finset.inter_comm]
  rw [hc_eq] at hsum_SA
  linarith

/-- Cardinality of `{i : Fin n | i.1 < m}` when `m ≤ n`. -/
lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    ((univ : Finset (Fin n)).filter (fun i : Fin n => i.1 < m)).card = m := by
  have hbij : ((univ : Finset (Fin n)).filter (fun i : Fin n => i.1 < m)).card =
      (Finset.range m).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro r hr
      have hrm : r < m := Finset.mem_range.mp hr
      exact ⟨⟨r, lt_of_lt_of_le hrm hm⟩, Finset.mem_filter.mpr ⟨mem_univ _, hrm⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Cardinality of `{i : Fin n | a ≤ i.1 ∧ i.1 < b}` when `a ≤ b ≤ n`. -/
lemma card_filter_val_Ico {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    ((univ : Finset (Fin n)).filter (fun i : Fin n => a ≤ i.1 ∧ i.1 < b)).card = b - a := by
  have heq : ((univ : Finset (Fin n)).filter (fun i : Fin n => a ≤ i.1 ∧ i.1 < b)) =
      ((univ : Finset (Fin n)).filter (fun i : Fin n => i.1 < b)) \
        ((univ : Finset (Fin n)).filter (fun i : Fin n => i.1 < a)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_lt]
    tauto
  have hsub : ((univ : Finset (Fin n)).filter (fun i : Fin n => i.1 < a)) ⊆
      ((univ : Finset (Fin n)).filter (fun i : Fin n => i.1 < b)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_filter_val_lt hbn, card_filter_val_lt (hab.trans hbn)]

/-! ### 3. Exact Fiber Count for `0 ∉ S`, `S ∩ A ≠ ∅`, `S ∩ C ≠ ∅` (CSS14 Eq. (3.19)-(3.20)) -/

/-- Exact fiber cardinality `|F_i|` of `k`-subsets containing `i` (`i ≠ i₀`), missing `i₀`,
and meeting `A` (where `i₀ ∈ A` and `A.card = k`). -/
lemma card_fiber_meet_one {n k : ℕ} {A : Finset (Fin n)} {i₀ i : Fin n}
    (hk : 2 ≤ k) (hAk : A.card = k) (hi₀A : i₀ ∈ A) (hii₀ : i ≠ i₀) (hiA_not : i ∉ A) :
    (((univ : Finset (Fin n)).powersetCard k).filter
      (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A)).card =
      (n - 2).choose (k - 1) - (n - k - 1).choose (k - 1) := by
  let All_i := ((univ : Finset (Fin n)).powersetCard k).filter (fun S => i ∈ S ∧ i₀ ∉ S)
  have hAll_eq : All_i = ((univ.erase i₀).powersetCard k).filter (fun S => i ∈ S) := by
    ext S
    simp only [All_i, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hSc, hiS, hi₀S⟩
      refine ⟨⟨fun z hz => Finset.mem_erase.mpr ⟨fun h => hi₀S (h ▸ hz), mem_univ z⟩, hSc⟩, hiS⟩
    · rintro ⟨⟨hsub, hSc⟩, hiS⟩
      exact ⟨hSc, hiS, fun h => (Finset.mem_erase.mp (hsub h)).1 rfl⟩
  have hAll_card : All_i.card = (n - 2).choose (k - 1) := by
    rw [hAll_eq, card_powersetCard_filter_mem (univ.erase i₀)
        (Finset.mem_erase.mpr ⟨hii₀, mem_univ i⟩) (by omega),
        Finset.card_erase_of_mem (mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rfl
  have hDisj_eq : All_i.filter (fun S => Disjoint S A) =
      ((univ : Finset (Fin n)).powersetCard k).filter (fun S => Disjoint S A ∧ i ∈ S) := by
    ext S
    simp only [All_i, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hSp, hiS, _⟩, hDA⟩
      exact ⟨hSp, hDA, hiS⟩
    · rintro ⟨hSp, hDA, hiS⟩
      exact ⟨⟨hSp, hiS, fun hi₀S => Finset.disjoint_left.mp hDA hi₀S hi₀A⟩, hDA⟩
  have hDisj_card : (All_i.filter (fun S => Disjoint S A)).card = (n - k - 1).choose (k - 1) := by
    rw [hDisj_eq, card_powersetCard_disjoint_and_mem A hiA_not (by omega), hAk]
  have hNot_eq : All_i.filter (fun S => ¬ Disjoint S A) =
      ((univ : Finset (Fin n)).powersetCard k).filter
        (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A) := by
    ext S; simp [All_i, and_assoc]
  have hsplit := card_filter_add_card_filter_not_eq All_i (fun S => Disjoint S A)
  have hle : (All_i.filter (fun S => Disjoint S A)).card ≤ All_i.card := by omega
  rw [← hNot_eq]
  omega

/-- Exact fiber cardinality `|F_i|` when `i ∈ A \ {i₀}` vs `i ∉ A ∪ C` (`A ∩ C = {i₀}`). -/
lemma card_fiber_in_symm {n k : ℕ} {A C : Finset (Fin n)} {i₀ i : Fin n}
    (hk : 2 ≤ k) (hAk : A.card = k) (hCk : C.card = k)
    (hAC : A ∩ C = {i₀}) (hiUC : i ∈ (A ∪ C) \ {i₀}) :
    (((univ : Finset (Fin n)).powersetCard k).filter
      (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A ∧ ¬ Disjoint S C)).card =
      (n - 2).choose (k - 1) - (n - k - 1).choose (k - 1) := by
  rcases Finset.mem_sdiff.mp hiUC with ⟨hi_u, hi_ne⟩
  have hii₀ : i ≠ i₀ := Finset.notMem_singleton.mp hi_ne
  have hi₀A : i₀ ∈ A := (Finset.mem_inter.mp (hAC ▸ Finset.mem_singleton_self i₀)).1
  have hi₀C : i₀ ∈ C := (Finset.mem_inter.mp (hAC ▸ Finset.mem_singleton_self i₀)).2
  rcases Finset.mem_union.mp hi_u with hiA | hiC
  · have hiC_not : i ∉ C := by
      intro hc
      have : i ∈ A ∩ C := Finset.mem_inter.mpr ⟨hiA, hc⟩
      rw [hAC] at this
      exact hii₀ (Finset.mem_singleton.mp this)
    have heq : (((univ : Finset (Fin n)).powersetCard k).filter
        (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A ∧ ¬ Disjoint S C)) =
        (((univ : Finset (Fin n)).powersetCard k).filter
          (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S C)) := by
      ext S
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => and_congr_right fun hiS => and_congr_right fun _ => ?_
      have hnotDA : ¬ Disjoint S A := Finset.not_disjoint_iff.mpr ⟨i, hiS, hiA⟩
      simp [hnotDA]
    rw [heq]
    exact card_fiber_meet_one hk hCk hi₀C hii₀ hiC_not
  · have hiA_not : i ∉ A := by
      intro ha
      have : i ∈ A ∩ C := Finset.mem_inter.mpr ⟨ha, hiC⟩
      rw [hAC] at this
      exact hii₀ (Finset.mem_singleton.mp this)
    have heq : (((univ : Finset (Fin n)).powersetCard k).filter
        (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A ∧ ¬ Disjoint S C)) =
        (((univ : Finset (Fin n)).powersetCard k).filter
          (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A)) := by
      ext S
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => and_congr_right fun hiS => ?_
      have hnotDC : ¬ Disjoint S C := Finset.not_disjoint_iff.mpr ⟨i, hiS, hiC⟩
      simp [hnotDC]
    rw [heq]
    exact card_fiber_meet_one hk hAk hi₀A hii₀ hiA_not

/-- Exact fiber cardinality `|F_i|` when `i ∉ A ∪ C` (`A ∩ C = {i₀}` so `(A ∪ C).card = 2 * k - 1`),
proved by inclusion-exclusion `|G_i ∩ H_i| = |G_i| + |H_i| - |G_i ∪ H_i|` (CSS14 Eq. (3.20)). -/
lemma card_fiber_outside {n k : ℕ} {A C : Finset (Fin n)} {i₀ i : Fin n}
    (hk : 2 ≤ k) (hAk : A.card = k) (hCk : C.card = k)
    (hAC : A ∩ C = {i₀}) (hi_out : i ∉ A ∪ C) :
    (((univ : Finset (Fin n)).powersetCard k).filter
      (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A ∧ ¬ Disjoint S C)).card =
      (n - 2).choose (k - 1) + (n - 2 * k).choose (k - 1) - 2 * (n - k - 1).choose (k - 1) := by
  have hiA_not : i ∉ A := fun h => hi_out (Finset.mem_union_left C h)
  have hiC_not : i ∉ C := fun h => hi_out (Finset.mem_union_right A h)
  have hi₀A : i₀ ∈ A := (Finset.mem_inter.mp (hAC ▸ Finset.mem_singleton_self i₀)).1
  have hi₀C : i₀ ∈ C := (Finset.mem_inter.mp (hAC ▸ Finset.mem_singleton_self i₀)).2
  have hii₀ : i ≠ i₀ := fun h => hiA_not (h ▸ hi₀A)
  have hUC_card : (A ∪ C).card = 2 * k - 1 := by
    have h := Finset.card_union_add_card_inter A C
    rw [hAk, hCk, hAC, Finset.card_singleton] at h
    omega
  let Gi := ((univ : Finset (Fin n)).powersetCard k).filter
    (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A)
  let Hi := ((univ : Finset (Fin n)).powersetCard k).filter
    (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S C)
  have hGi : Gi.card = (n - 2).choose (k - 1) - (n - k - 1).choose (k - 1) :=
    card_fiber_meet_one hk hAk hi₀A hii₀ hiA_not
  have hHi : Hi.card = (n - 2).choose (k - 1) - (n - k - 1).choose (k - 1) :=
    card_fiber_meet_one hk hCk hi₀C hii₀ hiC_not
  have hUnion_eq : Gi ∪ Hi = ((univ : Finset (Fin n)).powersetCard k).filter
      (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S (A ∪ C)) := by
    ext S
    simp only [Gi, Hi, Finset.mem_union, Finset.mem_filter, Finset.disjoint_union_right, not_and_or]
    tauto
  -- Count Gi ∪ Hi by complement inside All_i
  let All_i := ((univ : Finset (Fin n)).powersetCard k).filter (fun S => i ∈ S ∧ i₀ ∉ S)
  have hAll_card : All_i.card = (n - 2).choose (k - 1) := by
    have hAll_eq : All_i = ((univ.erase i₀).powersetCard k).filter (fun S => i ∈ S) := by
      ext S
      simp only [All_i, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hSc, hiS, hi₀S⟩
        refine ⟨⟨fun z hz => Finset.mem_erase.mpr ⟨fun h => hi₀S (h ▸ hz), mem_univ z⟩, hSc⟩, hiS⟩
      · rintro ⟨⟨hsub, hSc⟩, hiS⟩
        exact ⟨hSc, hiS, fun h => (Finset.mem_erase.mp (hsub h)).1 rfl⟩
    rw [hAll_eq, card_powersetCard_filter_mem (univ.erase i₀)
        (Finset.mem_erase.mpr ⟨hii₀, mem_univ i⟩) (by omega),
        Finset.card_erase_of_mem (mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rfl
  have hDisjUC_eq : All_i.filter (fun S => Disjoint S (A ∪ C)) =
      ((univ : Finset (Fin n)).powersetCard k).filter (fun S => Disjoint S (A ∪ C) ∧ i ∈ S) := by
    ext S
    simp only [All_i, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hSp, hiS, _⟩, hDUC⟩
      exact ⟨hSp, hDUC, hiS⟩
    · rintro ⟨hSp, hDUC, hiS⟩
      exact ⟨⟨hSp, hiS, fun hi₀S =>
        Finset.disjoint_left.mp hDUC hi₀S (Finset.mem_union_left C hi₀A)⟩, hDUC⟩
  have hDisjUC_card : (All_i.filter (fun S => Disjoint S (A ∪ C))).card =
      (n - 2 * k).choose (k - 1) := by
    rw [hDisjUC_eq, card_powersetCard_disjoint_and_mem (A ∪ C) hi_out (by omega), hUC_card]
    have : n - (2 * k - 1) - 1 = n - 2 * k := by omega
    rw [this]
  have hUnion_card : (Gi ∪ Hi).card = (n - 2).choose (k - 1) - (n - 2 * k).choose (k - 1) := by
    have hNotUC : All_i.filter (fun S => ¬ Disjoint S (A ∪ C)) = Gi ∪ Hi := by
      rw [hUnion_eq]; ext S; simp [All_i, and_assoc]
    have hsplit := card_filter_add_card_filter_not_eq All_i (fun S => Disjoint S (A ∪ C))
    rw [hNotUC, hDisjUC_card, hAll_card] at hsplit
    omega
  have hInter_eq : Gi ∩ Hi = ((univ : Finset (Fin n)).powersetCard k).filter
      (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A ∧ ¬ Disjoint S C) := by
    ext S; simp only [Gi, Hi, Finset.mem_inter, Finset.mem_filter]; tauto
  have hie := Finset.card_union_add_card_inter Gi Hi
  have hle1 : (n - k - 1).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hle2 : (n - 2 * k).choose (k - 1) ≤ (n - k - 1).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  rw [← hInter_eq]
  omega

/-- Convexity inequality `2 * (n - k - 1).choose (k - 1) ≤ (n - 2).choose (k - 1) + (n - 2 * k).choose (k - 1)`
when `2 ≤ k` and `2 * k < n`, obtained from `|Gi ∪ Hi| ≤ |Gi| + |Hi|` for an element outside `A ∪ C`. -/
lemma two_mul_choose_nk1_le {n k : ℕ} {A C : Finset (Fin n)} {i₀ i : Fin n}
    (hk : 2 ≤ k) (hAk : A.card = k) (hCk : C.card = k)
    (hAC : A ∩ C = {i₀}) (hi_out : i ∉ A ∪ C) :
    (n - 2).choose (k - 1) - (n - 2 * k).choose (k - 1) ≤
      2 * ((n - 2).choose (k - 1) - (n - k - 1).choose (k - 1)) := by
  have hiA_not : i ∉ A := fun h => hi_out (Finset.mem_union_left C h)
  have hiC_not : i ∉ C := fun h => hi_out (Finset.mem_union_right A h)
  have hi₀A : i₀ ∈ A := (Finset.mem_inter.mp (hAC ▸ Finset.mem_singleton_self i₀)).1
  have hi₀C : i₀ ∈ C := (Finset.mem_inter.mp (hAC ▸ Finset.mem_singleton_self i₀)).2
  have hii₀ : i ≠ i₀ := fun h => hiA_not (h ▸ hi₀A)
  have hUC_card : (A ∪ C).card = 2 * k - 1 := by
    have h := Finset.card_union_add_card_inter A C
    rw [hAk, hCk, hAC, Finset.card_singleton] at h
    omega
  let Gi := ((univ : Finset (Fin n)).powersetCard k).filter
    (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A)
  let Hi := ((univ : Finset (Fin n)).powersetCard k).filter
    (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S C)
  have hGi : Gi.card = (n - 2).choose (k - 1) - (n - k - 1).choose (k - 1) :=
    card_fiber_meet_one hk hAk hi₀A hii₀ hiA_not
  have hHi : Hi.card = (n - 2).choose (k - 1) - (n - k - 1).choose (k - 1) :=
    card_fiber_meet_one hk hCk hi₀C hii₀ hiC_not
  have hUnion_eq : Gi ∪ Hi = ((univ : Finset (Fin n)).powersetCard k).filter
      (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S (A ∪ C)) := by
    ext S
    simp only [Gi, Hi, Finset.mem_union, Finset.mem_filter, Finset.disjoint_union_right, not_and_or]
    tauto
  let All_i := ((univ : Finset (Fin n)).powersetCard k).filter (fun S => i ∈ S ∧ i₀ ∉ S)
  have hAll_card : All_i.card = (n - 2).choose (k - 1) := by
    have hAll_eq : All_i = ((univ.erase i₀).powersetCard k).filter (fun S => i ∈ S) := by
      ext S
      simp only [All_i, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨hSc, hiS, hi₀S⟩ =>
        ⟨⟨fun z hz => Finset.mem_erase.mpr ⟨fun h => hi₀S (h ▸ hz), mem_univ z⟩, hSc⟩, hiS⟩,
        fun ⟨⟨hsub, hSc⟩, hiS⟩ => ⟨hSc, hiS, fun h => (Finset.mem_erase.mp (hsub h)).1 rfl⟩⟩
    rw [hAll_eq, card_powersetCard_filter_mem (univ.erase i₀)
        (Finset.mem_erase.mpr ⟨hii₀, mem_univ i⟩) (by omega),
        Finset.card_erase_of_mem (mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rfl
  have hDisjUC_eq : All_i.filter (fun S => Disjoint S (A ∪ C)) =
      ((univ : Finset (Fin n)).powersetCard k).filter (fun S => Disjoint S (A ∪ C) ∧ i ∈ S) := by
    ext S
    simp only [All_i, Finset.mem_filter]
    exact ⟨fun ⟨⟨hSp, hiS, _⟩, hDUC⟩ => ⟨hSp, hDUC, hiS⟩,
      fun ⟨hSp, hDUC, hiS⟩ => ⟨⟨hSp, hiS, fun hi₀S =>
        Finset.disjoint_left.mp hDUC hi₀S (Finset.mem_union_left C hi₀A)⟩, hDUC⟩⟩
  have hDisjUC_card : (All_i.filter (fun S => Disjoint S (A ∪ C))).card =
      (n - 2 * k).choose (k - 1) := by
    rw [hDisjUC_eq, card_powersetCard_disjoint_and_mem (A ∪ C) hi_out (by omega), hUC_card]
    have : n - (2 * k - 1) - 1 = n - 2 * k := by omega
    rw [this]
  have hUnion_card : (Gi ∪ Hi).card = (n - 2).choose (k - 1) - (n - 2 * k).choose (k - 1) := by
    have hNotUC : All_i.filter (fun S => ¬ Disjoint S (A ∪ C)) = Gi ∪ Hi := by
      rw [hUnion_eq]; ext S; simp [All_i, and_assoc]
    have hsplit := card_filter_add_card_filter_not_eq All_i (fun S => Disjoint S (A ∪ C))
    rw [hNotUC, hDisjUC_card, hAll_card] at hsplit
    omega
  have hle := Finset.card_union_le Gi Hi
  omega

/-! ### 4. Antitone Core Theorem & Main Theorem -/

/-- Core theorem for antitone zero-sum weights with `k ≥ 2`, `8 * k ^ 2 ≤ n`, and `∃ i, x i ≠ 0`:
either every `k`-subset containing `0` has nonnegative sum (yielding at least `(n - 1).choose (k - 1)`
nonnegative `k`-subsets, with equality iff no other `k`-subset is nonnegative), or strictly more
than `(n - 1).choose (k - 1)` `k`-subsets have nonnegative sum. -/
lemma mul_8k_lt_sub_one {n k : ℕ} (hk : 2 ≤ k) (hn : 8 * k ^ 2 ≤ n) :
    (6 * k - 3) * (k - 1) + (2 * k - 1) * (k - 1) < n - 1 := by
  have heq : (6 * k - 3) * (k - 1) + (2 * k - 1) * (k - 1) = (8 * k - 4) * (k - 1) := by
    zify [show 3 ≤ 6 * k by omega, show 1 ≤ 2 * k by omega, show 4 ≤ 8 * k by omega,
      show 1 ≤ k by omega]
    ring
  have hlt : (8 * k - 4) * (k - 1) < 8 * k ^ 2 - 1 := by
    zify [show 4 ≤ 8 * k by omega, show 1 ≤ k by omega, show 1 ≤ 8 * k ^ 2 by nlinarith]
    nlinarith
  omega

lemma conv_add_eq {a1 a2 a3 : ℕ} (ha : a2 ≤ a1) (hb : a3 ≤ a2) (hc : a1 - a3 ≤ 2 * (a1 - a2)) :
    (a1 + a3 - 2 * a2) + (a2 - a3) = a1 - a2 := by
  omega

set_option maxHeartbeats 300000 in
lemma antitone_strict_or_star {n k : ℕ} (hk : 2 ≤ k) (hn : 8 * k ^ 2 ≤ n)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) (hanti : Antitone x) (hne0 : ∃ i, x i ≠ 0) :
    (∀ S ∈ (univ : Finset (Fin n)).powersetCard k, (⟨0, by nlinarith⟩ : Fin n) ∈ S →
      0 ≤ ∑ i ∈ S, x i) ∨
    (n - 1).choose (k - 1) < nonnegSubsetCount n k x := by
  by_cases hstar : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
      (⟨0, by nlinarith⟩ : Fin n) ∈ S → 0 ≤ ∑ i ∈ S, x i
  · exact Or.inl hstar
  · right
    push Not at hstar
    obtain ⟨T, hTp, h0T, hTneg⟩ := hstar
    by_contra! hle_M
    have hn32 : 32 ≤ n := by nlinarith
    have h2kn : 2 * k < n := by nlinarith
    have h2k2_lt : 2 * k * k + 2 ≤ n := by nlinarith
    let i₀ : Fin n := ⟨0, by omega⟩
    have hi₀_eq : (⟨0, by nlinarith⟩ : Fin n) = i₀ := rfl
    rw [hi₀_eq] at h0T
    let M : ℕ := (n - 1).choose (k - 1)
    let A : Finset (Fin n) := univ.filter (fun i : Fin n => i.1 < k)
    let C_tail : Finset (Fin n) := univ.filter (fun i : Fin n => k ≤ i.1 ∧ i.1 < 2 * k - 1)
    let C : Finset (Fin n) := insert i₀ C_tail
    have hAk : A.card = k := card_filter_val_lt (by nlinarith)
    have hCtail_card : C_tail.card = k - 1 := by
      have hc_ico : C_tail.card = 2 * k - 1 - k :=
        card_filter_val_Ico (n := n) (a := k) (b := 2 * k - 1) (by omega) (by omega)
      omega
    have hi₀_not_tail : i₀ ∉ C_tail := by simp [C_tail, i₀]; omega
    have hCk : C.card = k := by
      rw [Finset.card_insert_of_notMem hi₀_not_tail, hCtail_card]; omega
    have hi₀A : i₀ ∈ A := by simp [A, i₀]; omega
    have hAC : A ∩ C = {i₀} := by
      ext z
      simp only [A, C, C_tail, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzk, rfl | ⟨hkz, _⟩⟩
        · rfl
        · omega
      · rintro rfl
        exact ⟨by simp [i₀]; omega, Or.inl rfl⟩
    let bA : ℝ := ∑ i ∈ A, x i
    let bC : ℝ := ∑ i ∈ C, x i
    -- Maximality of A among all k-subsets
    have hmax_A : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ i ∈ S, x i ≤ bA := by
      intro S hSp
      have hSc : S.card = k := (Finset.mem_powersetCard.mp hSp).2
      refine sum_le_sum_of_card_eq_of_pivot (hSc.trans hAk.symm) x (x ⟨k - 1, by omega⟩) ?_ ?_
      · intro s hs
        have hsk : k ≤ s.1 := by
          have := (Finset.mem_sdiff.mp hs).2
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        exact hanti (show (⟨k - 1, by omega⟩ : Fin n) ≤ s by change k - 1 ≤ s.1; omega)
      · intro a ha
        have hak : a.1 < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
        exact hanti (show a ≤ (⟨k - 1, by omega⟩ : Fin n) by change a.1 ≤ k - 1; omega)
    have hbC_le_bA : bC ≤ bA :=
      hmax_A C (Finset.mem_powersetCard.mpr ⟨subset_univ _, hCk⟩)
    -- Strict positivity 0 < x i₀ and 0 < bA
    have hx0_pos : 0 < x i₀ := by
      by_contra! hx0_le
      have hall_le : ∀ i : Fin n, x i ≤ 0 := fun i =>
        (hanti (show i₀ ≤ i by change 0 ≤ i.1; omega)).trans hx0_le
      have hall_eq : ∀ i ∈ (univ : Finset (Fin n)), x i = 0 := by
        have hneg0 : ∑ i : Fin n, -x i = 0 := by rw [Finset.sum_neg_distrib, hx, neg_zero]
        have heq := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => neg_nonneg.mpr (hall_le i))).mp hneg0
        exact fun i hi => neg_eq_zero.mp (heq i hi)
      obtain ⟨j, hj⟩ := hne0
      exact hj (hall_eq j (mem_univ j))
    have hbA_pos : 0 < bA := by
      by_contra! hbA_le
      have hall_S_le : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ i ∈ S, x i ≤ 0 :=
        fun S hS => (hmax_A S hS).trans hbA_le
      have hsum0 := sum_powersetCard_all_eq_zero (k := k) (by omega) x hx
      have hall_S_eq : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ i ∈ S, x i = 0 := by
        have hneg0 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, -(∑ i ∈ S, x i) = 0 := by
          rw [Finset.sum_neg_distrib, hsum0, neg_zero]
        have heq := (Finset.sum_eq_zero_iff_of_nonneg
          (fun S hS => neg_nonneg.mpr (hall_S_le S hS))).mp hneg0
        exact fun S hS => neg_eq_zero.mp (heq S hS)
      -- Swap i₀ ∈ A with j_out = ⟨k, _⟩ ∉ A: both k-subsets sum to 0, so x j_out = x i₀ > 0, hence ∀ a ∈ A, x a > 0!
      let j_out : Fin n := ⟨k, by omega⟩
      have hj_out_notA : j_out ∉ A := by simp [A, j_out]
      let A' := insert j_out (A.erase i₀)
      have hj_ne : j_out ∉ A.erase i₀ := fun h => hj_out_notA (Finset.mem_of_mem_erase h)
      have hA'c : A'.card = k := by
        rw [Finset.card_insert_of_notMem hj_ne, Finset.card_erase_of_mem hi₀A, hAk]; omega
      have hA0 : ∑ i ∈ A, x i = 0 := hall_S_eq A (Finset.mem_powersetCard.mpr ⟨subset_univ _, hAk⟩)
      have hA'0 : ∑ i ∈ A', x i = 0 := hall_S_eq A' (Finset.mem_powersetCard.mpr ⟨subset_univ _, hA'c⟩)
      have hxj_eq : x j_out = x i₀ := by
        have hA_eq : ∑ i ∈ A, x i = x i₀ + ∑ i ∈ A.erase i₀, x i := (Finset.add_sum_erase A x hi₀A).symm
        have hA'_eq : ∑ i ∈ A', x i = x j_out + ∑ i ∈ A.erase i₀, x i := Finset.sum_insert hj_ne
        linarith only [hA0, hA'0, hA_eq, hA'_eq]
      have hA_all_pos : ∀ a ∈ A, 0 < x a := by
        intro a ha
        have hak : a.1 < k := (Finset.mem_filter.mp ha).2
        have hle_a : x j_out ≤ x a := hanti (show a ≤ j_out by change a.1 ≤ k; omega)
        linarith only [hx0_pos, hxj_eq, hle_a]
      have hbA_gt0 : 0 < ∑ a ∈ A, x a := Finset.sum_pos hA_all_pos ⟨i₀, hi₀A⟩
      linarith only [hA0, hbA_gt0]
    -- Maximality of C among k-subsets with (S ∩ A).card = 1
    have hmax_C : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k, (S ∩ A).card = 1 →
        ∑ i ∈ S, x i ≤ bC := by
      intro S hSp hc1
      have hSc : S.card = k := (Finset.mem_powersetCard.mp hSp).2
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
      have huS : u ∈ S := (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).1
      have huA : u ∈ A := (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).2
      have hxu : x u ≤ x i₀ := hanti (show i₀ ≤ u by change 0 ≤ u.1; omega)
      have hSe_card : (S.erase u).card = C_tail.card := by
        rw [Finset.card_erase_of_mem huS, hSc, hCtail_card]
      have hSe_le : ∑ i ∈ S.erase u, x i ≤ ∑ i ∈ C_tail, x i := by
        refine sum_le_sum_of_card_eq_of_pivot hSe_card x (x ⟨2 * k - 2, by omega⟩) ?_ ?_
        · intro s hs
          rcases Finset.mem_sdiff.mp hs with ⟨hsSe, hsNotTail⟩
          rcases Finset.mem_erase.mp hsSe with ⟨hsu, hsS⟩
          have hsNotA : s ∉ A := by
            intro hsA
            have : s ∈ S ∩ A := Finset.mem_inter.mpr ⟨hsS, hsA⟩
            rw [hu] at this
            exact hsu (Finset.mem_singleton.mp this)
          have hsk : k ≤ s.1 := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hsNotA
            exact hsNotA
          have hs2k : 2 * k - 1 ≤ s.1 := by
            simp only [C_tail, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hsNotTail
            exact hsNotTail hsk
          exact hanti (show (⟨2 * k - 2, by omega⟩ : Fin n) ≤ s by change 2 * k - 2 ≤ s.1; omega)
        · intro c hc
          have hcTail := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2
          exact hanti (show c ≤ (⟨2 * k - 2, by omega⟩ : Fin n) by change c.1 ≤ 2 * k - 2; omega)
      have hS_split : ∑ i ∈ S, x i = x u + ∑ i ∈ S.erase u, x i :=
        (Finset.add_sum_erase S x huS).symm
      have hC_split : bC = x i₀ + ∑ i ∈ C_tail, x i := Finset.sum_insert hi₀_not_tail
      linarith
    -- Upper bound helper: for any subset F of k-subsets, ∑ S ∈ F, w S ≤ (F ∩ Nonneg).card * max_bound
    let Nonneg := ((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)
    have hNonneg_le_M : Nonneg.card ≤ M := hle_M
    -- Lemma 3.2: Nonneg subsets meeting A have count >= (n - k - 1).choose (k - 1)
    let MeetA := ((univ : Finset (Fin n)).powersetCard k).filter (fun S => ¬ Disjoint S A)
    have hMeetA_sum : ∑ S ∈ MeetA, (∑ i ∈ S, x i) = ((n - k - 1).choose (k - 1) : ℝ) * bA := by
      have h := sum_powersetCard_not_disjoint_eq (k := k) A (by omega) x hx
      simpa [MeetA, hAk, bA] using h
    have hMeetA_nn_card : (n - k - 1).choose (k - 1) ≤ (MeetA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card := by
      have hup : ∑ S ∈ MeetA, (∑ i ∈ S, x i) ≤
          ((MeetA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) * bA := by
        calc ∑ S ∈ MeetA, (∑ i ∈ S, x i)
          _ ≤ ∑ S ∈ MeetA, (if 0 ≤ ∑ i ∈ S, x i then ∑ i ∈ S, x i else 0) := by
              refine Finset.sum_le_sum fun S _ => ?_
              split_ifs with h <;> linarith
          _ = ∑ S ∈ MeetA.filter (fun S => 0 ≤ ∑ i ∈ S, x i), (∑ i ∈ S, x i) :=
              (Finset.sum_filter _ _).symm
          _ ≤ ∑ _S ∈ MeetA.filter (fun S => 0 ≤ ∑ i ∈ S, x i), bA :=
              Finset.sum_le_sum fun S hS => hmax_A S (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
          _ = ((MeetA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) * bA := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hMeetA_sum] at hup
      have hreal : ((n - k - 1).choose (k - 1) : ℝ) ≤
          ((MeetA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) :=
        le_of_mul_le_mul_right hup hbA_pos
      exact_mod_cast hreal
    -- Lemma 3.5: Lower bound on bC via F1 = {S : (S ∩ A).card = 1}
    let F1 := ((univ : Finset (Fin n)).powersetCard k).filter (fun S => (S ∩ A).card = 1)
    have hF1_sum := sum_powersetCard_inter_card_one_eq A hAk hk (by omega) x hx
    have h_choose_nk1 : (n - 1).choose (k - 1) ≤
        (n - k - 1).choose (k - 1) + k * (n - 2).choose (k - 2) := by
      have h := choose_le_add_mul_pred (a := n - 1) (b := n - k - 1) (r := k - 1) (by omega) (by omega)
      have hsub1 : n - 1 - (n - k - 1) = k := by omega
      have hsub2 : n - 1 - 1 = n - 2 := by omega
      have hsub3 : k - 1 - 1 = k - 2 := by omega
      simpa [hsub1, hsub2, hsub3] using h
    have habs_n1 : ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ) =
        ((k - 1 : ℕ) : ℝ) * (M : ℝ) := by
      exact_mod_cast succ_mul_choose_pred_eq (n - 1) k (by omega) hk
    have h_nk1_real : ((n - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) ≥
        (((n - 1 : ℕ) : ℝ) - ((k * (k - 1) : ℕ) : ℝ)) * (M : ℝ) := by
      have hc : (M : ℝ) ≤ ((n - k - 1).choose (k - 1) : ℝ) + (k : ℝ) * ((n - 2).choose (k - 2) : ℝ) := by
        exact_mod_cast h_choose_nk1
      have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (n - 1))
      have hm' : ((n - 1 : ℕ) : ℝ) * (M : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) +
          (k : ℝ) * (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) := by
        have hd : ((n - 1 : ℕ) : ℝ) * (((n - k - 1).choose (k - 1) : ℝ) + (k : ℝ) * ((n - 2).choose (k - 2) : ℝ)) =
            ((n - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) +
            (k : ℝ) * (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) := by ring
        linarith only [hm, hd]
      rw [habs_n1] at hm'
      have hr : (((n - 1 : ℕ) : ℝ) - ((k * (k - 1) : ℕ) : ℝ)) * (M : ℝ) =
          ((n - 1 : ℕ) : ℝ) * (M : ℝ) - (k : ℝ) * (((k - 1 : ℕ) : ℝ) * (M : ℝ)) := by
        push_cast; ring
      linarith only [hm', hr]
    have h_k2_mono : ((n - k - 1).choose (k - 2) : ℝ) ≤ ((n - 2).choose (k - 2) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (k - 2) (by omega)
    have hbC_pos_and_lb :
        ((n - 1 : ℕ) : ℝ) * bC ≥
          (((n - 1 : ℕ) : ℝ) - (((2 * k - 1) * (k - 1) : ℕ) : ℝ)) * bA := by
      have hF1_nn_sub : F1.filter (fun S => 0 ≤ ∑ i ∈ S, x i) ⊆ Nonneg := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSF1, hSnn⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSF1).1, hSnn⟩
      have hF1_nn_le : (F1.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card ≤ M :=
        (Finset.card_le_card hF1_nn_sub).trans hNonneg_le_M
      -- Notice RHS of hF1_sum > 0, so F1 has at least one positive-sum element, hence bC > 0
      have hcoeff_pos : 0 < ((n - 1 : ℕ) : ℝ) *
          (((n - k - 1).choose (k - 1) : ℝ) -
            ((k - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 2) : ℝ)) := by
        have h1 : ((n - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 2) : ℝ) ≤
            ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * (M : ℝ)) := by
          calc ((n - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 2) : ℝ)
            _ ≤ ((n - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ) :=
                mul_le_mul_of_nonneg_left h_k2_mono (by positivity)
            _ = ((k - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) := by ring
            _ = ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * (M : ℝ)) := by rw [habs_n1]
        have hM_pos : (0 : ℝ) < (M : ℝ) := by
          have : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
          exact_mod_cast this
        have h2k_lt : (((2 * k - 1) * (k - 1) : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by
          have : (2 * k - 1) * (k - 1) < n - 1 := by
            have hm : (2 * k - 1) * (k - 1) ≤ (2 * k) * k := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
            omega
          exact_mod_cast this
        have h2k_eq : (((2 * k - 1) * (k - 1) : ℕ) : ℝ) =
            ((k * (k - 1) : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub (by omega : 1 ≤ k)]
          push_cast; ring
        have hpos_prod : 0 < (((n - 1 : ℕ) : ℝ) - (((2 * k - 1) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) :=
          mul_pos (by linarith) hM_pos
        rw [h2k_eq] at hpos_prod
        linarith [h_nk1_real, h1, hpos_prod]
      have hF1_sum_pos : 0 < ∑ S ∈ F1, (∑ i ∈ S, x i) := by
        rw [hF1_sum]
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        have hc' : 0 < ((n - k - 1).choose (k - 1) : ℝ) -
            ((k - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 2) : ℝ) :=
          pos_of_mul_pos_right hcoeff_pos (le_of_lt hn1_pos)
        exact mul_pos hc' hbA_pos
      have hbC_nonneg : 0 ≤ bC := by
        by_contra! hbC_neg
        have hall_neg : ∑ S ∈ F1, (∑ i ∈ S, x i) ≤ 0 :=
          Finset.sum_nonpos fun S hS =>
            (hmax_C S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2).trans (le_of_lt hbC_neg)
        linarith
      have hF1_up : ∑ S ∈ F1, (∑ i ∈ S, x i) ≤ (M : ℝ) * bC := by
        calc ∑ S ∈ F1, (∑ i ∈ S, x i)
          _ ≤ ∑ S ∈ F1, (if 0 ≤ ∑ i ∈ S, x i then ∑ i ∈ S, x i else 0) := by
              refine Finset.sum_le_sum fun S _ => ?_
              split_ifs with h <;> linarith
          _ = ∑ S ∈ F1.filter (fun S => 0 ≤ ∑ i ∈ S, x i), (∑ i ∈ S, x i) :=
              (Finset.sum_filter _ _).symm
          _ ≤ ∑ _S ∈ F1.filter (fun S => 0 ≤ ∑ i ∈ S, x i), bC :=
              Finset.sum_le_sum fun S hS =>
                hmax_C S (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
          _ = ((F1.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) * bC := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M : ℝ) * bC := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF1_nn_le) hbC_nonneg
      rw [hF1_sum] at hF1_up
      have hM_pos : (0 : ℝ) < (M : ℝ) := by
        have : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
        exact_mod_cast this
      have hm := mul_le_mul_of_nonneg_left hF1_up (Nat.cast_nonneg (n - 1))
      have hk1_ineq : ((n - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 2) : ℝ) ≤
          ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * (M : ℝ)) := by
        calc ((n - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 2) : ℝ)
          _ ≤ ((n - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ) :=
              mul_le_mul_of_nonneg_left h_k2_mono (by positivity)
          _ = ((k - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) := by ring
          _ = ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * (M : ℝ)) := by rw [habs_n1]
      have hcast_eq : (((2 * k - 1) * (k - 1) : ℕ) : ℝ) =
          (((k * (k - 1) : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) := by
        push_cast
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub (by omega : 1 ≤ k)]
        push_cast
        ring
      rw [hcast_eq]
      have hm_exp : ((n - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) * bA -
          (((n - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 2) : ℝ)) * bA ≤
          (M : ℝ) * (((n - 1 : ℕ) : ℝ) * bC) := by
        have hl : ((n - 1 : ℕ) : ℝ) * ((((n - k - 1).choose (k - 1) : ℝ) -
            ((k - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 2) : ℝ)) * bA) =
            ((n - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) * bA -
            (((n - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 2) : ℝ)) * bA := by ring
        have hr : ((n - 1 : ℕ) : ℝ) * ((M : ℝ) * bC) = (M : ℝ) * (((n - 1 : ℕ) : ℝ) * bC) := by ring
        linarith only [hm, hl, hr]
      have hnk_bA := mul_le_mul_of_nonneg_right h_nk1_real (le_of_lt hbA_pos)
      have hk1_bA := mul_le_mul_of_nonneg_right hk1_ineq (le_of_lt hbA_pos)
      have hcomb : (M : ℝ) * ((((n - 1 : ℕ) : ℝ) - (((k * (k - 1) : ℕ) : ℝ) +
          ((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ))) * bA) ≤
          (M : ℝ) * (((n - 1 : ℕ) : ℝ) * bC) := by
        have hid : ((((n - 1 : ℕ) : ℝ) - ((k * (k - 1) : ℕ) : ℝ)) * (M : ℝ)) * bA -
            (((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * (M : ℝ))) * bA =
            (M : ℝ) * ((((n - 1 : ℕ) : ℝ) - (((k * (k - 1) : ℕ) : ℝ) +
              ((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ))) * bA) := by ring
        linarith only [hm_exp, hnk_bA, hk1_bA, hid]
      exact le_of_mul_le_mul_left hcomb hM_pos
    -- Lemma 3.8 (`lotson1sets`): bound sum over S meeting both A and C
    let MeetC := ((univ : Finset (Fin n)).powersetCard k).filter (fun S => ¬ Disjoint S C)
    let MeetBoth := ((univ : Finset (Fin n)).powersetCard k).filter
      (fun S => ¬ Disjoint S A ∧ ¬ Disjoint S C)
    let MeetC_DisjA := ((univ : Finset (Fin n)).powersetCard k).filter
      (fun S => Disjoint S A ∧ ¬ Disjoint S C)
    have hMeetC_split : ∑ S ∈ MeetC, (∑ i ∈ S, x i) =
        ∑ S ∈ MeetC_DisjA, (∑ i ∈ S, x i) + ∑ S ∈ MeetBoth, (∑ i ∈ S, x i) := by
      have h := (Finset.sum_filter_add_sum_filter_not MeetC (fun S => Disjoint S A)
        (fun S => ∑ i ∈ S, x i)).symm
      have heq1 : MeetC.filter (fun S => Disjoint S A) = MeetC_DisjA := by
        ext S; simp only [MeetC, MeetC_DisjA, Finset.mem_filter]; tauto
      have heq2 : MeetC.filter (fun S => ¬ Disjoint S A) = MeetBoth := by
        ext S; simp only [MeetC, MeetBoth, Finset.mem_filter]; tauto
      rw [heq1, heq2] at h
      exact h
    have hMeetC_sum : ∑ S ∈ MeetC, (∑ i ∈ S, x i) = ((n - k - 1).choose (k - 1) : ℝ) * bC := by
      have h := sum_powersetCard_not_disjoint_eq (k := k) C (by omega) x hx
      simpa [MeetC, hCk, bC] using h
    -- Disjointness of MeetC_DisjA ∩ Nonneg and MeetA ∩ Nonneg inside Nonneg
    have hDisj_nn_le : (MeetC_DisjA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card +
        (MeetA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card ≤ M := by
      have hdisj : Disjoint (MeetC_DisjA.filter (fun S => 0 ≤ ∑ i ∈ S, x i))
          (MeetA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)) := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        have hd1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
        have hd2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        exact hd2 hd1
      have hunion_sub : (MeetC_DisjA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)) ∪
          (MeetA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)) ⊆ Nonneg := by
        intro S hS
        rcases Finset.mem_union.mp hS with h1 | h2
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1,
            (Finset.mem_filter.mp h1).2⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1,
            (Finset.mem_filter.mp h2).2⟩
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card hunion_sub).trans hNonneg_le_M
    have hMeetC_DisjA_up : ∑ S ∈ MeetC_DisjA, (∑ i ∈ S, x i) ≤
        ((M : ℝ) - ((n - k - 1).choose (k - 1) : ℝ)) * bA := by
      have hc_le : ((MeetC_DisjA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) ≤
          (M : ℝ) - ((n - k - 1).choose (k - 1) : ℝ) := by
        have : (MeetC_DisjA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card +
            (n - k - 1).choose (k - 1) ≤ M := by omega
        have hcast : ((MeetC_DisjA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) +
            ((n - k - 1).choose (k - 1) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
        linarith
      calc ∑ S ∈ MeetC_DisjA, (∑ i ∈ S, x i)
        _ ≤ ∑ S ∈ MeetC_DisjA, (if 0 ≤ ∑ i ∈ S, x i then ∑ i ∈ S, x i else 0) := by
            refine Finset.sum_le_sum fun S _ => ?_
            split_ifs with h <;> linarith
        _ = ∑ S ∈ MeetC_DisjA.filter (fun S => 0 ≤ ∑ i ∈ S, x i), (∑ i ∈ S, x i) :=
            (Finset.sum_filter _ _).symm
        _ ≤ ∑ _S ∈ MeetC_DisjA.filter (fun S => 0 ≤ ∑ i ∈ S, x i), bA :=
            Finset.sum_le_sum fun S hS =>
              hmax_A S (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
        _ = ((MeetC_DisjA.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) * bA := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((M : ℝ) - ((n - k - 1).choose (k - 1) : ℝ)) * bA :=
            mul_le_mul_of_nonneg_right hc_le (le_of_lt hbA_pos)
    -- Split MeetBoth into Star0 = {S : i₀ ∈ S} and No0 = {S ∈ MeetBoth : i₀ ∉ S}
    let Star0 := ((univ : Finset (Fin n)).powersetCard k).filter (fun S => i₀ ∈ S)
    let No0 := ((univ : Finset (Fin n)).powersetCard k).filter
      (fun S => i₀ ∉ S ∧ ¬ Disjoint S A ∧ ¬ Disjoint S C)
    have hMeetBoth_split : ∑ S ∈ MeetBoth, (∑ i ∈ S, x i) =
        ∑ S ∈ Star0, (∑ i ∈ S, x i) + ∑ S ∈ No0, (∑ i ∈ S, x i) := by
      have h := (Finset.sum_filter_add_sum_filter_not MeetBoth (fun S => i₀ ∈ S)
        (fun S => ∑ i ∈ S, x i)).symm
      have hi₀C : i₀ ∈ C := Finset.mem_insert_self i₀ C_tail
      have heq1 : MeetBoth.filter (fun S => i₀ ∈ S) = Star0 := by
        ext S
        simp only [MeetBoth, Star0, Finset.mem_filter]
        exact ⟨fun ⟨⟨hSp, _⟩, h0S⟩ => ⟨hSp, h0S⟩,
          fun ⟨hSp, h0S⟩ => ⟨⟨hSp, Finset.not_disjoint_iff.mpr ⟨i₀, h0S, hi₀A⟩,
            Finset.not_disjoint_iff.mpr ⟨i₀, h0S, hi₀C⟩⟩, h0S⟩⟩
      have heq2 : MeetBoth.filter (fun S => ¬ i₀ ∈ S) = No0 := by
        ext S
        simp only [MeetBoth, No0, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h4, h2, h3⟩,
          fun ⟨h1, h4, h2, h3⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
      rw [heq1, heq2] at h
      exact h
    -- Upper bound on ∑ S ∈ No0, (∑ i ∈ S, x i) via exact fiber counts F2 and F2k (CSS14 Eq. (3.21))
    have hNo0_up : ((n - 1 : ℕ) : ℝ) * (∑ S ∈ No0, (∑ i ∈ S, x i)) ≤
        (2 * (((k - 1 : ℕ) : ℝ) ^ 2)) * (M : ℝ) * bA := by
      let F2 : ℕ := (n - 2).choose (k - 1) - (n - k - 1).choose (k - 1)
      let F2k : ℕ := (n - 2).choose (k - 1) + (n - 2 * k).choose (k - 1) - 2 * (n - k - 1).choose (k - 1)
      have hswap : ∑ S ∈ No0, (∑ i ∈ S, x i) =
          ∑ i ∈ univ.erase i₀, (No0.filter (fun S => i ∈ S)).card • x i := by
        calc ∑ S ∈ No0, (∑ i ∈ S, x i)
          _ = ∑ S ∈ No0, ∑ i ∈ univ.erase i₀, (if i ∈ S then x i else 0) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have h0not : i₀ ∉ S := (Finset.mem_filter.mp hS).2.1
              have hsub : S ⊆ univ.erase i₀ := fun z hz =>
                Finset.mem_erase.mpr ⟨fun h => h0not (h ▸ hz), mem_univ z⟩
              exact sum_eq_sum_ite_of_subset hsub x
          _ = ∑ i ∈ univ.erase i₀, ∑ S ∈ No0, (if i ∈ S then x i else 0) := Finset.sum_comm
          _ = ∑ i ∈ univ.erase i₀, (No0.filter (fun S => i ∈ S)).card • x i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const]
      let Mid := (A ∪ C) \ {i₀}
      let Out := univ \ (A ∪ C)
      have hpart_erase : univ.erase i₀ = Mid ∪ Out := by
        ext z
        rw [Finset.mem_union]
        simp only [Mid, Out, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_sdiff, Finset.mem_singleton]
        by_cases hzu : z ∈ A ∪ C
        · simp [hzu]
        · simp only [hzu, false_and, not_false_eq_true]
          exact ⟨fun _ => Or.inr ⟨trivial, trivial⟩,
            fun _ h => by subst h; exact hzu (Finset.mem_union_left C hi₀A)⟩
      have hdisj_MO : Disjoint Mid Out := by
        rw [Finset.disjoint_left]
        intro z hzM hzO
        exact (Finset.mem_sdiff.mp hzO).2 (Finset.mem_sdiff.mp hzM).1
      rw [hswap, hpart_erase, Finset.sum_union hdisj_MO]
      have hMid_congr : ∀ i ∈ Mid, (No0.filter (fun S => i ∈ S)).card • x i = (F2 : ℝ) * x i := by
        intro i hi
        have heq : No0.filter (fun S => i ∈ S) =
            ((univ : Finset (Fin n)).powersetCard k).filter
              (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A ∧ ¬ Disjoint S C) := by
          ext S; simp only [No0, Finset.mem_filter]; tauto
        rw [heq, card_fiber_in_symm hk hAk hCk hAC hi, nsmul_eq_mul]
      have hOut_congr : ∀ i ∈ Out, (No0.filter (fun S => i ∈ S)).card • x i = (F2k : ℝ) * x i := by
        intro i hi
        have heq : No0.filter (fun S => i ∈ S) =
            ((univ : Finset (Fin n)).powersetCard k).filter
              (fun S => i ∈ S ∧ i₀ ∉ S ∧ ¬ Disjoint S A ∧ ¬ Disjoint S C) := by
          ext S; simp only [No0, Finset.mem_filter]; tauto
        rw [heq, card_fiber_outside hk hAk hCk hAC (Finset.mem_sdiff.mp hi).2, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hMid_congr, Finset.sum_congr rfl hOut_congr,
          ← Finset.mul_sum, ← Finset.mul_sum]
      -- Express ∑ i ∈ Mid, x i and ∑ i ∈ Out, x i via bA, bC, x i₀
      have hsum_UC : ∑ i ∈ A ∪ C, x i = bA + bC - x i₀ := by
        have h := Finset.sum_union_inter (s₁ := A) (s₂ := C) (f := x)
        rw [hAC, Finset.sum_singleton] at h
        dsimp [bA, bC]
        linarith
      have hi₀_UC : i₀ ∈ A ∪ C := Finset.mem_union_left C hi₀A
      have hMid_sum : ∑ i ∈ Mid, x i = bA + bC - 2 * x i₀ := by
        have h : Mid = (A ∪ C).erase i₀ := by ext z; simp [Mid, Finset.mem_erase, and_comm]
        rw [h, ← Finset.add_sum_erase _ _ hi₀_UC] at *
        linarith
      have hOut_sum : ∑ i ∈ Out, x i = x i₀ - bA - bC := by
        have hsplit := Finset.sum_sdiff_eq_sub (f := x) (subset_univ (A ∪ C))
        dsimp [Out]
        linarith [hx, hsum_UC]
      -- Order relations on F2 and F2k
      have hle_a : (n - k - 1).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      have hle_b : (n - 2 * k).choose (k - 1) ≤ (n - k - 1).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      have hdiff_F : (F2 : ℝ) - (F2k : ℝ) =
          ((n - k - 1).choose (k - 1) : ℝ) - ((n - 2 * k).choose (k - 1) : ℝ) := by
        have hi_out_2k : (⟨2 * k, h2kn⟩ : Fin n) ∉ A ∪ C := by
          simp only [A, C, C_tail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, i₀, Fin.ext_iff]
          omega
        have hconv := two_mul_choose_nk1_le hk hAk hCk hAC hi_out_2k
        have hnat : F2k + ((n - k - 1).choose (k - 1) - (n - 2 * k).choose (k - 1)) = F2 :=
          conv_add_eq hle_a hle_b hconv
        have hc : (F2k : ℝ) + (((n - k - 1).choose (k - 1) : ℝ) - ((n - 2 * k).choose (k - 1) : ℝ)) =
            (F2 : ℝ) := by
          rw [← Nat.cast_sub hle_b, ← Nat.cast_add, hnat]
        linarith
      have h2F2_ge : (F2k : ℝ) ≤ 2 * (F2 : ℝ) := by
        have : (0 : ℝ) ≤ (F2 : ℝ) - (F2k : ℝ) := by
          rw [hdiff_F]
          exact sub_nonneg.mpr (by exact_mod_cast hle_b)
        have : (0 : ℝ) ≤ (F2 : ℝ) := Nat.cast_nonneg F2
        linarith
      have hdiff_tel : (n - k - 1).choose (k - 1) ≤
          (n - 2 * k).choose (k - 1) + (k - 1) * (n - 2).choose (k - 2) := by
        have h1 := choose_le_add_mul_pred (a := n - k - 1) (b := n - 2 * k) (r := k - 1)
          (by omega) (by omega)
        have hsub : n - k - 1 - (n - 2 * k) = k - 1 := by omega
        have hmono : (n - k - 1 - 1).choose (k - 2) ≤ (n - 2).choose (k - 2) :=
          Nat.choose_le_choose (k - 2) (by omega)
        rw [hsub] at h1
        exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmono) _)
      have hdiff_F_le : (F2 : ℝ) - (F2k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ) := by
        rw [hdiff_F]
        have hc : ((n - k - 1).choose (k - 1) : ℝ) ≤
            ((n - 2 * k).choose (k - 1) : ℝ) + ((k - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ) := by
          exact_mod_cast hdiff_tel
        linarith
      have hraw_No0 : (F2 : ℝ) * (∑ i ∈ Mid, x i) + (F2k : ℝ) * (∑ i ∈ Out, x i) ≤
          2 * ((F2 : ℝ) - (F2k : ℝ)) * bA := by
        rw [hMid_sum, hOut_sum]
        have hge_diff : 0 ≤ (F2 : ℝ) - (F2k : ℝ) := by
          rw [hdiff_F]; exact sub_nonneg.mpr (by exact_mod_cast hle_b)
        have hx_term : 0 ≤ (2 * (F2 : ℝ) - (F2k : ℝ)) * x i₀ :=
          mul_nonneg (by linarith [h2F2_ge]) (le_of_lt hx0_pos)
        have hb_term : ((F2 : ℝ) - (F2k : ℝ)) * bC ≤ ((F2 : ℝ) - (F2k : ℝ)) * bA :=
          mul_le_mul_of_nonneg_left hbC_le_bA hge_diff
        have hid : (F2 : ℝ) * (bA + bC - 2 * x i₀) + (F2k : ℝ) * (x i₀ - bA - bC) =
            ((F2 : ℝ) - (F2k : ℝ)) * bA + ((F2 : ℝ) - (F2k : ℝ)) * bC -
            (2 * (F2 : ℝ) - (F2k : ℝ)) * x i₀ := by ring
        have hrhs : 2 * ((F2 : ℝ) - (F2k : ℝ)) * bA =
            ((F2 : ℝ) - (F2k : ℝ)) * bA + ((F2 : ℝ) - (F2k : ℝ)) * bA := by ring
        linarith only [hx_term, hb_term, hid, hrhs]
      calc ((n - 1 : ℕ) : ℝ) * ((F2 : ℝ) * (∑ i ∈ Mid, x i) + (F2k : ℝ) * (∑ i ∈ Out, x i))
        _ ≤ ((n - 1 : ℕ) : ℝ) * (2 * ((F2 : ℝ) - (F2k : ℝ)) * bA) :=
            mul_le_mul_of_nonneg_left hraw_No0 (Nat.cast_nonneg _)
        _ ≤ ((n - 1 : ℕ) : ℝ) * (2 * (((k - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) * bA) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hbA_pos)
        _ = 2 * ((k - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) * bA := by ring
        _ = (2 * (((k - 1 : ℕ) : ℝ) ^ 2)) * (M : ℝ) * bA := by rw [habs_n1]; ring
    -- Combine into lower bound on Star0 ∩ Nonneg (`lotson1sets`, Lemma 3.8)
    have hStar0_nn_lb :
        (((n - 1 : ℕ) : ℝ) - (((6 * k - 3) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) * ((Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) := by
      -- First lower bound ((n - 1)^2) * ∑ S ∈ MeetBoth, w S
      have hMeetBoth_lb :
          ((n - 1 : ℕ) : ℝ) * (∑ S ∈ MeetBoth, (∑ i ∈ S, x i)) ≥
            (((n - 1 : ℕ) : ℝ) - (((4 * k - 1) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) * bA := by
        have heq_MB : ∑ S ∈ MeetBoth, (∑ i ∈ S, x i) =
            ((n - k - 1).choose (k - 1) : ℝ) * bC - ∑ S ∈ MeetC_DisjA, (∑ i ∈ S, x i) := by
          linarith [hMeetC_split, hMeetC_sum]
        have hMB1 : ∑ S ∈ MeetBoth, (∑ i ∈ S, x i) ≥
            ((n - k - 1).choose (k - 1) : ℝ) * (bA + bC) - (M : ℝ) * bA := by
          linarith [heq_MB, hMeetC_DisjA_up]
        have hbAbC : ((n - 1 : ℕ) : ℝ) * (bA + bC) ≥
            (2 * ((n - 1 : ℕ) : ℝ) - (((2 * k - 1) * (k - 1) : ℕ) : ℝ)) * bA := by
          linarith [hbC_pos_and_lb]
        have hpos_2n : 0 ≤ 2 * ((n - 1 : ℕ) : ℝ) - (((2 * k - 1) * (k - 1) : ℕ) : ℝ) := by
          have : (2 * k - 1) * (k - 1) ≤ 2 * (n - 1) := by
            have hm : (2 * k - 1) * (k - 1) ≤ (2 * k) * k := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
            omega
          have hc : (((2 * k - 1) * (k - 1) : ℕ) : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith
        have hprod : (((n - 1 : ℕ) : ℝ) ^ 2) * (∑ S ∈ MeetBoth, (∑ i ∈ S, x i)) ≥
            (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - (((4 * k - 1) * (k - 1) : ℕ) : ℝ))) *
              (M : ℝ) * bA := by
          have hm1 : (((n - 1 : ℕ) : ℝ) ^ 2) * (∑ S ∈ MeetBoth, (∑ i ∈ S, x i)) ≥
              (((n - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ)) *
                (((n - 1 : ℕ) : ℝ) * (bA + bC)) -
              (((n - 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) * bA := by
            have hsq := mul_le_mul_of_nonneg_left hMB1 (sq_nonneg ((n - 1 : ℕ) : ℝ))
            have hid : (((n - 1 : ℕ) : ℝ) ^ 2) * (((n - k - 1).choose (k - 1) : ℝ) * (bA + bC) - (M : ℝ) * bA) =
                (((n - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ)) * (((n - 1 : ℕ) : ℝ) * (bA + bC)) -
                (((n - 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) * bA := by ring
            linarith only [hsq, hid]
          have hm2 : (((n - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ)) *
                (((n - 1 : ℕ) : ℝ) * (bA + bC)) ≥
              ((((n - 1 : ℕ) : ℝ) - ((k * (k - 1) : ℕ) : ℝ)) * (M : ℝ)) *
                ((2 * ((n - 1 : ℕ) : ℝ) - (((2 * k - 1) * (k - 1) : ℕ) : ℝ)) * bA) := by
            refine mul_le_mul ?_ hbAbC (mul_nonneg hpos_2n (le_of_lt hbA_pos)) ?_
            · exact h_nk1_real
            · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have h4k : (((4 * k - 1) * (k - 1) : ℕ) : ℝ) =
              2 * ((k * (k - 1) : ℕ) : ℝ) + (((2 * k - 1) * (k - 1) : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
                Nat.cast_sub (by omega : 1 ≤ 4 * k), Nat.cast_sub (by omega : 1 ≤ 2 * k),
                Nat.cast_sub (by omega : 1 ≤ k)]
            push_cast
            ring
          have hnonneg_cross : 0 ≤ ((k * (k - 1) : ℕ) : ℝ) *
              (((2 * k - 1) * (k - 1) : ℕ) : ℝ) * (M : ℝ) * bA := by positivity
          rw [h4k]
          have hid2 : ((((n - 1 : ℕ) : ℝ) - ((k * (k - 1) : ℕ) : ℝ)) * (M : ℝ)) *
              ((2 * ((n - 1 : ℕ) : ℝ) - (((2 * k - 1) * (k - 1) : ℕ) : ℝ)) * bA) -
              (((n - 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) * bA =
              (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - (2 * ((k * (k - 1) : ℕ) : ℝ) +
                (((2 * k - 1) * (k - 1) : ℕ) : ℝ)))) * (M : ℝ) * bA +
              ((k * (k - 1) : ℕ) : ℝ) * (((2 * k - 1) * (k - 1) : ℕ) : ℝ) * (M : ℝ) * bA := by ring
          linarith only [hm1, hm2, hnonneg_cross, hid2]
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        have hprod' : ((n - 1 : ℕ) : ℝ) * ((((n - 1 : ℕ) : ℝ) -
            (((4 * k - 1) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) * bA) ≤
            ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) * (∑ S ∈ MeetBoth, (∑ i ∈ S, x i))) := by
          have hl : (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - (((4 * k - 1) * (k - 1) : ℕ) : ℝ))) * (M : ℝ) * bA =
              ((n - 1 : ℕ) : ℝ) * ((((n - 1 : ℕ) : ℝ) - (((4 * k - 1) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) * bA) := by ring
          have hr : (((n - 1 : ℕ) : ℝ) ^ 2) * (∑ S ∈ MeetBoth, (∑ i ∈ S, x i)) =
              ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) * (∑ S ∈ MeetBoth, (∑ i ∈ S, x i))) := by ring
          linarith only [hprod, hl, hr]
        exact le_of_mul_le_mul_left hprod' hn1_pos
      have hStar0_sum_lb :
          ((n - 1 : ℕ) : ℝ) * (∑ S ∈ Star0, (∑ i ∈ S, x i)) ≥
            (((n - 1 : ℕ) : ℝ) - (((6 * k - 3) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) * bA := by
        have h6k : (((6 * k - 3) * (k - 1) : ℕ) : ℝ) =
            (((4 * k - 1) * (k - 1) : ℕ) : ℝ) + 2 * (((k - 1 : ℕ) : ℝ) ^ 2) := by
          rw [Nat.cast_mul, Nat.cast_mul,
              Nat.cast_sub (by omega : 3 ≤ 6 * k), Nat.cast_sub (by omega : 1 ≤ 4 * k),
              Nat.cast_sub (by omega : 1 ≤ k)]
          push_cast
          ring
        have hMB_mul : ((n - 1 : ℕ) : ℝ) * (∑ S ∈ MeetBoth, (∑ i ∈ S, x i)) =
            ((n - 1 : ℕ) : ℝ) * (∑ S ∈ Star0, (∑ i ∈ S, x i)) +
            ((n - 1 : ℕ) : ℝ) * (∑ S ∈ No0, (∑ i ∈ S, x i)) := by
          rw [hMeetBoth_split, mul_add]
        rw [h6k]
        linarith only [hMB_mul, hMeetBoth_lb, hNo0_up]
      have hStar0_up : ∑ S ∈ Star0, (∑ i ∈ S, x i) ≤
          ((Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) * bA := by
        calc ∑ S ∈ Star0, (∑ i ∈ S, x i)
          _ ≤ ∑ S ∈ Star0, (if 0 ≤ ∑ i ∈ S, x i then ∑ i ∈ S, x i else 0) := by
              refine Finset.sum_le_sum fun S _ => ?_
              split_ifs with h <;> linarith
          _ = ∑ S ∈ Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i), (∑ i ∈ S, x i) :=
              (Finset.sum_filter _ _).symm
          _ ≤ ∑ _S ∈ Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i), bA :=
              Finset.sum_le_sum fun S hS =>
                hmax_A S (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
          _ = ((Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) * bA := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hm_up := mul_le_mul_of_nonneg_left hStar0_up (Nat.cast_nonneg (n - 1))
      have hcomb : (((n - 1 : ℕ) : ℝ) - (((6 * k - 3) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) * bA ≤
          (((n - 1 : ℕ) : ℝ) * ((Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ)) * bA := by
        linarith
      exact le_of_mul_le_mul_right hcomb hbA_pos
    -- Lemma 4.6 (`nonnegTset`): disjoint from T (which contains i₀!)
    let DisjT_nn := ((univ : Finset (Fin n)).powersetCard k).filter
      (fun S => Disjoint S T ∧ 0 ≤ ∑ i ∈ S, x i)
    have hDisjT_card : (n - 2 * k).choose (k - 1) ≤ DisjT_nn.card :=
      card_nonneg_disjoint_of_neg_sum (by omega) (by omega) T
        (Finset.mem_powersetCard.mp hTp).2 x hx hTneg
    have h_choose_n2k : M ≤ (n - 2 * k).choose (k - 1) + (2 * k - 1) * (n - 2).choose (k - 2) := by
      have h := choose_le_add_mul_pred (a := n - 1) (b := n - 2 * k) (r := k - 1)
        (by omega) (by omega)
      have hsub1 : n - 1 - (n - 2 * k) = 2 * k - 1 := by omega
      have hsub2 : n - 1 - 1 = n - 2 := by omega
      have hsub3 : k - 1 - 1 = k - 2 := by omega
      simpa [M, hsub1, hsub2, hsub3] using h
    have hDisjT_lb :
        (((n - 1 : ℕ) : ℝ) - (((2 * k - 1) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) * (DisjT_nn.card : ℝ) := by
      have hc1 : (M : ℝ) ≤ ((n - 2 * k).choose (k - 1) : ℝ) +
          ((2 * k - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ) := by exact_mod_cast h_choose_n2k
      have hc2 : ((n - 2 * k).choose (k - 1) : ℝ) ≤ (DisjT_nn.card : ℝ) := by
        exact_mod_cast hDisjT_card
      have hc12 : (M : ℝ) ≤ (DisjT_nn.card : ℝ) + ((2 * k - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ) := by
        linarith only [hc1, hc2]
      have hm := mul_le_mul_of_nonneg_left hc12 (Nat.cast_nonneg (n - 1))
      have hm' : ((n - 1 : ℕ) : ℝ) * (M : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) * (DisjT_nn.card : ℝ) +
          ((2 * k - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) := by
        have hd : ((n - 1 : ℕ) : ℝ) * ((DisjT_nn.card : ℝ) +
            ((2 * k - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) =
            ((n - 1 : ℕ) : ℝ) * (DisjT_nn.card : ℝ) +
            ((2 * k - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 2) : ℝ)) := by ring
        linarith only [hm, hd]
      rw [habs_n1] at hm'
      have hr : (((n - 1 : ℕ) : ℝ) - (((2 * k - 1) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) =
          ((n - 1 : ℕ) : ℝ) * (M : ℝ) -
          ((2 * k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * (M : ℝ)) := by
        push_cast; ring
      linarith only [hm', hr]
    -- Disjointness between (Star0 ∩ Nonneg) and DisjT_nn inside Nonneg
    have hTotal_nn : (Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card + DisjT_nn.card ≤ M := by
      have hdisj : Disjoint (Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i)) DisjT_nn := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        have h0S : i₀ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hdT : Disjoint S T := (Finset.mem_filter.mp h2).2.1
        exact Finset.disjoint_left.mp hdT h0S h0T
      have hunion_sub : (Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i)) ∪ DisjT_nn ⊆ Nonneg := by
        intro S hS
        rcases Finset.mem_union.mp hS with h1 | h2
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1,
            (Finset.mem_filter.mp h1).2⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2.2⟩
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card hunion_sub).trans hNonneg_le_M
    -- Grand finale contradiction: (8k - 4)(k - 1) < n - 1 for n >= 8 * k ^ 2, k >= 2!
    have hsum_real : ((n - 1 : ℕ) : ℝ) *
        (((Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) + (DisjT_nn.card : ℝ)) ≤
        ((n - 1 : ℕ) : ℝ) * (M : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact_mod_cast hTotal_nn
    have h8k_lt : (((6 * k - 3) * (k - 1) : ℕ) : ℝ) + (((2 * k - 1) * (k - 1) : ℕ) : ℝ) <
        ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast mul_8k_lt_sub_one hk hn
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have hpos_m : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega : k - 1 ≤ n - 1)
      exact_mod_cast hpos_m
    have hstrict := mul_lt_mul_of_pos_right h8k_lt hM_pos
    have hid_fin : (((n - 1 : ℕ) : ℝ) - (((6 * k - 3) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) +
        (((n - 1 : ℕ) : ℝ) - (((2 * k - 1) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) =
        2 * (((n - 1 : ℕ) : ℝ) * (M : ℝ)) -
        ((((6 * k - 3) * (k - 1) : ℕ) : ℝ) + (((2 * k - 1) * (k - 1) : ℕ) : ℝ)) * (M : ℝ) := by ring
    have hsum_dist : ((n - 1 : ℕ) : ℝ) *
        (((Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) + (DisjT_nn.card : ℝ)) =
        ((n - 1 : ℕ) : ℝ) * ((Star0.filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card : ℝ) +
        ((n - 1 : ℕ) : ℝ) * (DisjT_nn.card : ℝ) := by ring
    linarith only [hStar0_nn_lb, hDisjT_lb, hsum_real, hstrict, hid_fin, hsum_dist]

/-- Proof of `ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.quadratic`
(Chowdhury-Sarkis-Shahriari 2014, Theorem 1.4, inequality part). -/
theorem mms_quadratic_proof (n k : ℕ) (hk : 1 ≤ k) (hn : 8 * k ^ 2 ≤ n)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · -- Case k = 1
    rw [Nat.sub_self, Nat.choose_zero_right]
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by nlinarith⟩, mem_univ _⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin n, 0 ≤ x i := by
      by_contra! hall
      have hneg : ∑ i : Fin n, x i < 0 := Finset.sum_neg (fun i _ => hall i) hne
      linarith
    refine Finset.card_pos.mpr ⟨{i}, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨subset_univ _, Finset.card_singleton i⟩, by simpa using hi⟩
  · -- Case k >= 2
    by_cases hzero : ∀ i : Fin n, x i = 0
    · unfold nonnegSubsetCount
      have hall : ((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i) =
          (univ : Finset (Fin n)).powersetCard k := by
        refine Finset.filter_true_of_mem fun S _ => ?_
        simp [hzero]
      rw [hall, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hkn_lt : k < n := by nlinarith
      have hkn : n = (n - 1) + 1 := by omega
      have hkk : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hkn, hkk]
      rw [Nat.choose_succ_succ]
      omega
    · push Not at hzero
      let σ := Tuple.sort (fun i => -x i)
      let y := x ∘ σ
      have hy_sum : ∑ i : Fin n, y i = 0 := Equiv.sum_comp σ x |>.trans hx
      have hy_anti : Antitone y := by
        intro i j hij
        have hm := Tuple.monotone_sort (fun k => -x k) hij
        simp only [Function.comp_apply, neg_le_neg_iff] at hm
        exact hm
      have hy_ne0 : ∃ i : Fin n, y i ≠ 0 := by
        obtain ⟨j, hj⟩ := hzero
        exact ⟨σ.symm j, by simpa [y] using hj⟩
      rw [← nonnegSubsetCount_comp_perm x σ]
      rcases antitone_strict_or_star hk2 hn y hy_sum hy_anti hy_ne0 with hstar | hlt
      · let i₀ : Fin n := ⟨0, by nlinarith⟩
        have hsub : (((univ : Finset (Fin n)).powersetCard k).filter (fun S => i₀ ∈ S)) ⊆
            (((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, y i)) := by
          intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSp, h0S⟩
          exact Finset.mem_filter.mpr ⟨hSp, hstar S hSp h0S⟩
        have hcard_star :
            (((univ : Finset (Fin n)).powersetCard k).filter (fun S => i₀ ∈ S)).card =
              (n - 1).choose (k - 1) := by
          rw [card_powersetCard_filter_mem univ (mem_univ i₀) hk, Finset.card_univ, Fintype.card_fin]
        rw [← hcard_star]
        exact Finset.card_le_card hsub
      · exact le_of_lt hlt

/-- Full Theorem 1.4 of Chowdhury-Sarkis-Shahriari (2014), including the star characterization of
equality: when `2 ≤ k`, `8 * k ^ 2 ≤ n`, `∑ i, x i = 0`, and `nonnegSubsetCount n k x =
(n - 1).choose (k - 1)`, the family of nonnegative `k`-subsets is a star centered at a single
element `j₀ : Fin n`. -/
theorem mms_quadratic_star_equality (n k : ℕ) (hk : 2 ≤ k) (hn : 8 * k ^ 2 ≤ n)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0)
    (heq : nonnegSubsetCount n k x = (n - 1).choose (k - 1)) :
    ∃ j₀ : Fin n,
      ((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i) =
        ((univ : Finset (Fin n)).powersetCard k).filter (fun S => j₀ ∈ S) := by
  have hne0 : ∃ i : Fin n, x i ≠ 0 := by
    by_contra! hall0
    have hall : ((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i) =
        (univ : Finset (Fin n)).powersetCard k :=
      Finset.filter_true_of_mem fun S _ => by simp [hall0]
    have hcnt : nonnegSubsetCount n k x = n.choose k := by
      unfold nonnegSubsetCount
      rw [hall, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hkn_lt0 : k + 1 < n := by nlinarith
    have hpos_extra : 0 < (n - 1).choose k := Nat.choose_pos (by omega)
    have hpascal : n.choose k = (n - 1).choose (k - 1) + (n - 1).choose k := by
      have hkn_lt : k < n := by nlinarith
      have hkn : n = (n - 1) + 1 := by omega
      have hkk : k = (k - 1) + 1 := by omega
      have hc := Nat.choose_succ_succ (n - 1) (k - 1)
      simpa [← hkn, ← hkk] using hc
    omega
  let σ := Tuple.sort (fun i => -x i)
  let y := x ∘ σ
  have hy_sum : ∑ i : Fin n, y i = 0 := Equiv.sum_comp σ x |>.trans hx
  have hy_anti : Antitone y := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun k => -x k) hij
    simp only [Function.comp_apply, neg_le_neg_iff] at hm
    exact hm
  have hy_ne0 : ∃ i : Fin n, y i ≠ 0 := by
    obtain ⟨j, hj⟩ := hne0
    exact ⟨σ.symm j, by simpa [y] using hj⟩
  have hy_cnt : nonnegSubsetCount n k y = (n - 1).choose (k - 1) :=
    (nonnegSubsetCount_comp_perm x σ).trans heq
  rcases antitone_strict_or_star hk hn y hy_sum hy_anti hy_ne0 with hstar | hlt
  · let i₀ : Fin n := ⟨0, by nlinarith⟩
    refine ⟨σ i₀, ?_⟩
    have hsub : (((univ : Finset (Fin n)).powersetCard k).filter (fun S => σ i₀ ∈ S)) ⊆
        (((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, h0S⟩
      rcases Finset.mem_powersetCard.mp hSp with ⟨_, hSc⟩
      refine Finset.mem_filter.mpr ⟨hSp, ?_⟩
      let S' := S.map σ.symm.toEmbedding
      have hS'p : S' ∈ (univ : Finset (Fin n)).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨subset_univ _, by rw [Finset.card_map, hSc]⟩
      have hi₀S' : i₀ ∈ S' := by
        simp only [S', Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨σ i₀, h0S, by simp⟩
      have hsum_eq : ∑ i ∈ S', y i = ∑ i ∈ S, x i := by
        simp [S', y, Finset.sum_map]
      rw [← hsum_eq]
      exact hstar S' hS'p hi₀S'
    have hcard_eq :
        (((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card ≤
          (((univ : Finset (Fin n)).powersetCard k).filter (fun S => σ i₀ ∈ S)).card := by
      rw [card_powersetCard_filter_mem univ (mem_univ (σ i₀)) (by omega),
          Finset.card_univ, Fintype.card_fin]
      exact le_of_eq heq
    exact (Finset.eq_of_subset_of_card_le hsub hcard_eq).symm
  · omega

end ManickamMiklosSinghiConjecture
