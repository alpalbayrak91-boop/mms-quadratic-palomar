/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MMSQuadratic.Defs

@[expose] public section

/-!
# Binomial Telescoping and Subset Double-Counting Identities

Pure `Finset` double-counting replacements for the Bose-Mesner eigenvalue identities (Lemmas 2.2,
3.2, 3.5, and 3.8) of Chowdhury, Sarkis, and Shahriari (*J. Combin. Theory Ser. A* 128 (2014),
84-103), together with an integer binomial telescoping bound eliminating all rational fractions.
-/

open Finset

namespace ManickamMiklosSinghiConjecture

/-! ### 1. Binomial Coefficient Identities and Integer Telescoping -/

/-- Integer telescoping upper bound on binomial differences:
for `b ≤ a` and `1 ≤ r`, `a.choose r ≤ b.choose r + (a - b) * (a - 1).choose (r - 1)`. -/
lemma choose_le_add_mul_pred {a b r : ℕ} (hb : b ≤ a) (hr : 1 ≤ r) :
    a.choose r ≤ b.choose r + (a - b) * (a - 1).choose (r - 1) := by
  induction a, hb using Nat.le_induction with
  | base => simp
  | succ m hbm ih =>
    rcases r with _ | r'
    · omega
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hsucc : (m + 1).choose (r' + 1) = m.choose (r' + 1) + m.choose r' :=
      (Nat.choose_succ_succ m r').trans (Nat.add_comm _ _)
    have hmono : (m - 1).choose r' ≤ m.choose r' :=
      Nat.choose_le_choose r' (Nat.sub_le m 1)
    have hsub : m + 1 - b = (m - b) + 1 := Nat.succ_sub hbm
    have hmul : (m - b) * (m - 1).choose r' ≤ (m - b) * m.choose r' :=
      Nat.mul_le_mul_left _ hmono
    rw [hsucc, hsub, Nat.add_mul, one_mul]
    omega

/-- Absorption identity `(m + 1) * m.choose r = (r + 1) * (m + 1).choose (r + 1)`. -/
lemma succ_mul_choose_pred_eq (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    m * (m - 1).choose (k - 2) = (k - 1) * m.choose (k - 1) := by
  rcases m with _ | m'
  · omega
  rcases k with _ | _ | k'
  · omega
  · omega
  have h := Nat.add_one_mul_choose_eq m' k'
  simpa [Nat.mul_comm] using h

/-! ### 2. Cardinalities of Constrained `k`-Subsets of `Fin n` -/

/-- Helper rewriting `U.filter (· ∈ S)` to `S` whenever `S ⊆ U`. -/
lemma filter_mem_eq_of_subset {α : Type*} [DecidableEq α] {U S : Finset α} (hSU : S ⊆ U) :
    U.filter (fun j => j ∈ S) = S := by
  ext j
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hSU h, h⟩⟩

/-- Rewrite `∑ i ∈ S, f i` as `∑ i ∈ U, (if i ∈ S then f i else 0)` when `S ⊆ U`. -/
lemma sum_eq_sum_ite_of_subset {α : Type*} [DecidableEq α] {U S : Finset α} (hSU : S ⊆ U)
    (f : α → ℝ) :
    ∑ i ∈ S, f i = ∑ i ∈ U, (if i ∈ S then f i else 0) := by
  rw [← Finset.sum_filter, filter_mem_eq_of_subset hSU]

/-- Number of `k`-subsets of a finite set `U` containing a fixed `i ∈ U`. -/
lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α] (U : Finset α)
    {i : α} (hi : i ∈ U) {k : ℕ} (hk : 1 ≤ k) :
    ((U.powersetCard k).filter (fun S => i ∈ S)).card = (U.card - 1).choose (k - 1) := by
  rcases k with _ | k'
  · omega
  have hbij : ((U.powersetCard (k' + 1)).filter (fun S => i ∈ S)).card =
      ((U.erase i).powersetCard k').card := by
    refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hiS⟩
      rcases Finset.mem_powersetCard.mp hSp with ⟨hSU, hSc⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_erase.mp hz with ⟨hzi, hzS⟩
        exact Finset.mem_erase.mpr ⟨hzi, hSU hzS⟩
      · rw [Finset.card_erase_of_mem hiS, hSc, Nat.add_sub_cancel]
    · intro S₁ hS₁ S₂ hS₂ heq
      have hi₁ := (Finset.mem_filter.mp hS₁).2
      have hi₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTc⟩
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
      refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self i T⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzT
        · exact hi
        · exact Finset.mem_of_mem_erase (hTU hzT)
      · rw [Finset.card_insert_of_notMem hiT, hTc]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hi, Nat.add_sub_cancel]

/-- `k`-subsets of `univ : Finset (Fin n)` disjoint from `A` are exactly `(univ \ A).powersetCard k`. -/
lemma filter_powersetCard_disjoint_eq {n k : ℕ} (A : Finset (Fin n)) :
    ((univ : Finset (Fin n)).powersetCard k).filter (fun S => Disjoint S A) =
      (univ \ A).powersetCard k := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.subset_sdiff, and_comm]

/-- Number of `k`-subsets of `Fin n` disjoint from `A` and containing `j ∉ A`. -/
lemma card_powersetCard_disjoint_and_mem {n k : ℕ} (A : Finset (Fin n)) {j : Fin n}
    (hj : j ∉ A) (hk : 1 ≤ k) :
    (((univ : Finset (Fin n)).powersetCard k).filter (fun S => Disjoint S A ∧ j ∈ S)).card =
      (n - A.card - 1).choose (k - 1) := by
  have heq : (((univ : Finset (Fin n)).powersetCard k).filter (fun S => Disjoint S A ∧ j ∈ S)) =
      ((univ \ A).powersetCard k).filter (fun S => j ∈ S) := by
    rw [← filter_powersetCard_disjoint_eq, Finset.filter_filter]
  rw [heq, card_powersetCard_filter_mem (univ \ A) (Finset.mem_sdiff.mpr ⟨mem_univ j, hj⟩) hk,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- Number of `k`-subsets `S` of `Fin n` with `S ∩ A = {a}` for `a ∈ A`. -/
lemma card_powersetCard_inter_eq_singleton {n k : ℕ} (A : Finset (Fin n)) {a : Fin n}
    (ha : a ∈ A) (hk : 1 ≤ k) :
    (((univ : Finset (Fin n)).powersetCard k).filter (fun S => S ∩ A = {a})).card =
      (n - A.card).choose (k - 1) := by
  rcases k with _ | k'
  · omega
  have hbij : (((univ : Finset (Fin n)).powersetCard (k' + 1)).filter (fun S => S ∩ A = {a})).card =
      ((univ \ A).powersetCard k').card := by
    refine Finset.card_bij (fun S _ => S.erase a) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hSA⟩
      rcases Finset.mem_powersetCard.mp hSp with ⟨_, hSc⟩
      have haS : a ∈ S := (Finset.mem_inter.mp (hSA ▸ Finset.mem_singleton_self a)).1
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_erase.mp hz with ⟨hza, hzS⟩
        refine Finset.mem_sdiff.mpr ⟨mem_univ z, fun hzA => hza ?_⟩
        have hz_in : z ∈ S ∩ A := Finset.mem_inter.mpr ⟨hzS, hzA⟩
        rw [hSA] at hz_in
        exact Finset.mem_singleton.mp hz_in
      · rw [Finset.card_erase_of_mem haS, hSc, Nat.add_sub_cancel]
    · intro S₁ hS₁ S₂ hS₂ heq
      have ha₁ : a ∈ S₁ :=
        (Finset.mem_inter.mp ((Finset.mem_filter.mp hS₁).2 ▸ Finset.mem_singleton_self a)).1
      have ha₂ : a ∈ S₂ :=
        (Finset.mem_inter.mp ((Finset.mem_filter.mp hS₂).2 ▸ Finset.mem_singleton_self a)).1
      rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTc⟩
      have haT : a ∉ T := fun h => (Finset.mem_sdiff.mp (hTU h)).2 ha
      refine ⟨insert a T, ?_, Finset.erase_insert haT⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem haT, hTc]
      · ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hzT, hzA⟩
          · rfl
          · exact ((Finset.mem_sdiff.mp (hTU hzT)).2 hzA).elim
        · rintro rfl
          exact ⟨Or.inl rfl, ha⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- Number of `k`-subsets `S` of `Fin n` with `(S ∩ A).card = 1` and `j ∈ S` for `j ∉ A`. -/
lemma card_powersetCard_inter_card_one_and_mem {n k : ℕ} (A : Finset (Fin n)) {j : Fin n}
    (hj : j ∉ A) (hk : 2 ≤ k) :
    (((univ : Finset (Fin n)).powersetCard k).filter (fun S => (S ∩ A).card = 1 ∧ j ∈ S)).card =
      A.card * (n - A.card - 1).choose (k - 2) := by
  have hpart : (((univ : Finset (Fin n)).powersetCard k).filter (fun S => (S ∩ A).card = 1 ∧ j ∈ S)) =
      A.biUnion (fun a => (((univ : Finset (Fin n)).powersetCard k).filter
        (fun S => S ∩ A = {a} ∧ j ∈ S))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hSp, hc1, hjS⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      have haA : a ∈ A := (Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a)).2
      exact ⟨a, haA, hSp, ha, hjS⟩
    · rintro ⟨a, _, hSp, ha, hjS⟩
      exact ⟨hSp, by rw [ha, Finset.card_singleton], hjS⟩
  have hdisj : (A : Set (Fin n)).PairwiseDisjoint (fun a =>
      (((univ : Finset (Fin n)).powersetCard k).filter (fun S => S ∩ A = {a} ∧ j ∈ S))) := by
    intro a₁ _ a₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h₁ h₂
    have e₁ := (Finset.mem_filter.mp h₁).2.1
    have e₂ := (Finset.mem_filter.mp h₂).2.1
    rw [e₁] at e₂
    exact hne (Finset.singleton_injective e₂)
  rw [hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ a ∈ A,
      (((univ : Finset (Fin n)).powersetCard k).filter (fun S => S ∩ A = {a} ∧ j ∈ S)).card =
        (n - A.card - 1).choose (k - 2) := by
    intro a ha
    rcases k with _ | _ | k'
    · omega
    · omega
    have hbij : (((univ : Finset (Fin n)).powersetCard (k' + 2)).filter
        (fun S => S ∩ A = {a} ∧ j ∈ S)).card =
        (((univ \ A).erase j).powersetCard k').card := by
      refine Finset.card_bij (fun S _ => (S.erase a).erase j) ?_ ?_ ?_
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSp, hSA, hjS⟩
        rcases Finset.mem_powersetCard.mp hSp with ⟨_, hSc⟩
        have haS : a ∈ S := (Finset.mem_inter.mp (hSA ▸ Finset.mem_singleton_self a)).1
        have hja : j ≠ a := fun h => hj (h ▸ ha)
        have hjSe : j ∈ S.erase a := Finset.mem_erase.mpr ⟨hja, hjS⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro z hz
          rcases Finset.mem_erase.mp hz with ⟨hzj, hzSe⟩
          rcases Finset.mem_erase.mp hzSe with ⟨hza, hzS⟩
          refine Finset.mem_erase.mpr ⟨hzj, Finset.mem_sdiff.mpr ⟨mem_univ z, fun hzA => hza ?_⟩⟩
          have hz_in : z ∈ S ∩ A := Finset.mem_inter.mpr ⟨hzS, hzA⟩
          rw [hSA] at hz_in
          exact Finset.mem_singleton.mp hz_in
        · rw [Finset.card_erase_of_mem hjSe, Finset.card_erase_of_mem haS, hSc]
          omega
      · intro S₁ hS₁ S₂ hS₂ heq
        rcases Finset.mem_filter.mp hS₁ with ⟨_, hSA₁, hjS₁⟩
        rcases Finset.mem_filter.mp hS₂ with ⟨_, hSA₂, hjS₂⟩
        have ha₁ : a ∈ S₁ := (Finset.mem_inter.mp (hSA₁ ▸ Finset.mem_singleton_self a)).1
        have ha₂ : a ∈ S₂ := (Finset.mem_inter.mp (hSA₂ ▸ Finset.mem_singleton_self a)).1
        have hja : j ≠ a := fun h => hj (h ▸ ha)
        have hj₁ : j ∈ S₁.erase a := Finset.mem_erase.mpr ⟨hja, hjS₁⟩
        have hj₂ : j ∈ S₂.erase a := Finset.mem_erase.mpr ⟨hja, hjS₂⟩
        have he₁ : S₁.erase a = S₂.erase a := by
          rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, heq]
        rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, he₁]
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTc⟩
        have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
        have haT : a ∉ T := fun h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hTU h))).2 ha
        have hja : j ≠ a := fun h => hj (h ▸ ha)
        have ha_ins : a ∉ insert j T := by simp [haT, hja.symm]
        refine ⟨insert a (insert j T), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hjT, hTc]
          · ext z
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | hzT, hzA⟩
              · rfl
              · exact (hj hzA).elim
              · exact ((Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hTU hzT))).2 hzA).elim
            · rintro rfl
              exact ⟨Or.inl rfl, ha⟩
          · simp
        · rw [Finset.erase_insert ha_ins, Finset.erase_insert hjT]
    rw [hbij, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨mem_univ j, hj⟩),
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-! ### 3. Bose-Mesner Double-Counting Sum Identities -/

/-- Sum over all `k`-subsets of `Fin n` vanishes when `∑ i, x i = 0`. -/
lemma sum_powersetCard_all_eq_zero {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, (∑ i ∈ S, x i) = 0 := by
  let P := (univ : Finset (Fin n)).powersetCard k
  have hswap : ∑ S ∈ P, (∑ i ∈ S, x i) =
      ∑ i : Fin n, (P.filter (fun S => i ∈ S)).card • x i := by
    calc ∑ S ∈ P, (∑ i ∈ S, x i)
      _ = ∑ S ∈ P, ∑ i : Fin n, (if i ∈ S then x i else 0) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          exact sum_eq_sum_ite_of_subset (subset_univ S) x
      _ = ∑ i : Fin n, ∑ S ∈ P, (if i ∈ S then x i else 0) := Finset.sum_comm
      _ = ∑ i : Fin n, (P.filter (fun S => i ∈ S)).card • x i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const]
  rw [hswap]
  have hcard : ∀ i : Fin n,
      (P.filter (fun S => i ∈ S)).card • x i = ((n - 1).choose (k - 1) : ℝ) * x i := by
    intro i
    dsimp only [P]
    rw [card_powersetCard_filter_mem univ (mem_univ i) hk, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  simp_rw [hcard, ← Finset.mul_sum, hx, mul_zero]

/-- Sum of `∑ i ∈ S, x i` over `k`-subsets `S` disjoint from `A` equals
`- ((n - A.card - 1).choose (k - 1)) * ∑ i ∈ A, x i` when `∑ i, x i = 0`. -/
lemma sum_powersetCard_disjoint_eq {n k : ℕ} (A : Finset (Fin n)) (hk : 1 ≤ k)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    ∑ S ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun S => Disjoint S A), (∑ i ∈ S, x i) =
      -(((n - A.card - 1).choose (k - 1) : ℝ) * (∑ i ∈ A, x i)) := by
  let D := ((univ : Finset (Fin n)).powersetCard k).filter (fun S => Disjoint S A)
  have hswap : ∑ S ∈ D, (∑ i ∈ S, x i) =
      ∑ j ∈ univ \ A, (D.filter (fun S => j ∈ S)).card • x j := by
    calc ∑ S ∈ D, (∑ i ∈ S, x i)
      _ = ∑ S ∈ D, ∑ j ∈ univ \ A, (if j ∈ S then x j else 0) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hsub : S ⊆ univ \ A := by
            dsimp only [D] at hS
            rw [filter_powersetCard_disjoint_eq] at hS
            exact (Finset.mem_powersetCard.mp hS).1
          exact sum_eq_sum_ite_of_subset hsub x
      _ = ∑ j ∈ univ \ A, ∑ S ∈ D, (if j ∈ S then x j else 0) := Finset.sum_comm
      _ = ∑ j ∈ univ \ A, (D.filter (fun S => j ∈ S)).card • x j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const]
  rw [hswap]
  have hterm : ∀ j ∈ univ \ A,
      (D.filter (fun S => j ∈ S)).card • x j = ((n - A.card - 1).choose (k - 1) : ℝ) * x j := by
    intro j hj
    have hjA : j ∉ A := (Finset.mem_sdiff.mp hj).2
    have hdf : D.filter (fun S => j ∈ S) =
        ((univ : Finset (Fin n)).powersetCard k).filter (fun S => Disjoint S A ∧ j ∈ S) := by
      ext S; simp [D, and_assoc]
    rw [hdf, card_powersetCard_disjoint_and_mem A hjA hk, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hcomp : ∑ j ∈ univ \ A, x j = -(∑ i ∈ A, x i) := by
    have hsplit := Finset.sum_sdiff_eq_sub (f := x) (subset_univ A)
    linarith [hx]
  rw [hcomp]
  ring

/-- Sum of `∑ i ∈ S, x i` over `k`-subsets `S` intersecting `A` equals
`((n - A.card - 1).choose (k - 1)) * ∑ i ∈ A, x i` (CSS14 Eq. (3.3)). -/
lemma sum_powersetCard_not_disjoint_eq {n k : ℕ} (A : Finset (Fin n)) (hk : 1 ≤ k)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    ∑ S ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun S => ¬ Disjoint S A),
        (∑ i ∈ S, x i) =
      ((n - A.card - 1).choose (k - 1) : ℝ) * (∑ i ∈ A, x i) := by
  have htot := sum_powersetCard_all_eq_zero hk x hx
  have hdisj := sum_powersetCard_disjoint_eq A hk x hx
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((univ : Finset (Fin n)).powersetCard k) (fun S => Disjoint S A) (fun S => ∑ i ∈ S, x i)
  linarith

/-- Sum of `∑ i ∈ S, x i` over `k`-subsets `S` with `(S ∩ A).card = 1` equals
`((n - k - 1).choose (k - 1) - (k - 1) * (n - k - 1).choose (k - 2)) * ∑ i ∈ A, x i`
(CSS14 Eq. (3.15)). -/
lemma sum_powersetCard_inter_card_one_eq {n k : ℕ} (A : Finset (Fin n)) (hAk : A.card = k)
    (hk : 2 ≤ k) (hn : 2 * k ≤ n) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    ∑ S ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun S => (S ∩ A).card = 1),
        (∑ i ∈ S, x i) =
      (((n - k - 1).choose (k - 1) : ℝ) -
        ((k - 1 : ℕ) : ℝ) * ((n - k - 1).choose (k - 2) : ℝ)) * (∑ i ∈ A, x i) := by
  let F1 := ((univ : Finset (Fin n)).powersetCard k).filter (fun S => (S ∩ A).card = 1)
  have hswap : ∑ S ∈ F1, (∑ i ∈ S, x i) = ∑ i : Fin n, (F1.filter (fun S => i ∈ S)).card • x i := by
    calc ∑ S ∈ F1, (∑ i ∈ S, x i)
      _ = ∑ S ∈ F1, ∑ i : Fin n, (if i ∈ S then x i else 0) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          exact sum_eq_sum_ite_of_subset (subset_univ S) x
      _ = ∑ i : Fin n, ∑ S ∈ F1, (if i ∈ S then x i else 0) := Finset.sum_comm
      _ = ∑ i : Fin n, (F1.filter (fun S => i ∈ S)).card • x i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const]
  rw [hswap, ← Finset.sum_sdiff (subset_univ A)]
  have h_inA : ∀ a ∈ A,
      (F1.filter (fun S => a ∈ S)).card • x a = ((n - k).choose (k - 1) : ℝ) * x a := by
    intro a ha
    have heq : F1.filter (fun S => a ∈ S) =
        ((univ : Finset (Fin n)).powersetCard k).filter (fun S => S ∩ A = {a}) := by
      ext S
      simp only [F1, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hSp, hc1⟩, haS⟩
        refine ⟨hSp, ?_⟩
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
        have ha_in : a ∈ S ∩ A := Finset.mem_inter.mpr ⟨haS, ha⟩
        rw [hu] at ha_in
        rw [Finset.mem_singleton.mp ha_in, hu]
      · rintro ⟨hSp, hSA⟩
        have haS : a ∈ S := (Finset.mem_inter.mp (hSA ▸ Finset.mem_singleton_self a)).1
        exact ⟨⟨hSp, by rw [hSA, Finset.card_singleton]⟩, haS⟩
    rw [heq, card_powersetCard_inter_eq_singleton A ha (by omega), hAk, nsmul_eq_mul]
  have h_outA : ∀ j ∈ univ \ A,
      (F1.filter (fun S => j ∈ S)).card • x j =
        ((k * (n - k - 1).choose (k - 2) : ℕ) : ℝ) * x j := by
    intro j hj
    have hjA : j ∉ A := (Finset.mem_sdiff.mp hj).2
    have heq : F1.filter (fun S => j ∈ S) =
        ((univ : Finset (Fin n)).powersetCard k).filter (fun S => (S ∩ A).card = 1 ∧ j ∈ S) := by
      ext S; simp [F1, and_assoc]
    rw [heq, card_powersetCard_inter_card_one_and_mem A hjA hk, hAk, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h_inA, Finset.sum_congr rfl h_outA, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcomp : ∑ j ∈ univ \ A, x j = -(∑ i ∈ A, x i) := by
    have hsplit := Finset.sum_sdiff_eq_sub (f := x) (subset_univ A)
    linarith [hx]
  have hpascal : (n - k).choose (k - 1) =
      (n - k - 1).choose (k - 1) + (n - k - 1).choose (k - 2) := by
    rcases k with _ | _ | k'
    · omega
    · omega
    have hnk : n - (k' + 2) = (n - (k' + 2) - 1) + 1 := by omega
    conv_lhs => rw [hnk]
    exact (Nat.choose_succ_succ (n - (k' + 2) - 1) k').trans (Nat.add_comm _ _)
  rw [hcomp, hpascal, Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  ring

end ManickamMiklosSinghiConjecture
