/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MMSQuadratic.DoubleCount

@[expose] public section

/-!
# Inductive Bipartite Double-Counting for Divisible Sets and Negative-Subset Extension

Formalizes Section 4 (Lemma 4.1 and Lemma 4.6, `nonnegTset`) of Chowdhury, Sarkis, and Shahriari
(*J. Combin. Theory Ser. A* 128 (2014), 84-103). Instead of averaging over symmetric-group
stabilizers, we prove the divisible Manickam-Singhi bound (`R.card = q * k`) directly on any
`Finset` by induction on `q` and bipartite double-counting between negative and nonnegative
disjoint `k`-subsets.
-/

open Finset

namespace ManickamMiklosSinghiConjecture

/-- Partition cardinality `|s.filter p| + |s.filter (¬ p ·)| = |s|`. -/
lemma card_filter_add_card_filter_not_eq {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa [Finset.sum_const] using h

/-- Absorption identity `k * m.choose k = m * (m - 1).choose (k - 1)` for `1 ≤ k` and `1 ≤ m`. -/
lemma mul_choose_eq_mul_choose_pred (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    k * m.choose k = m * (m - 1).choose (k - 1) := by
  rcases m with _ | m'
  · omega
  rcases k with _ | k'
  · omega
  have h := Nat.add_one_mul_choose_eq m' k'
  simpa [Nat.mul_comm] using h.symm

/-- Divisible Manickam-Singhi theorem via inductive bipartite double-counting:
for any `R : Finset α` of cardinality `q * k` (`1 ≤ q`, `1 ≤ k`) with `0 < ∑ i ∈ R, x i`,
at least `(q * k - 1).choose (k - 1)` `k`-subsets of `R` have nonnegative sum. -/
lemma card_nonneg_powersetCard_mul {α : Type*} [DecidableEq α] {q k : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) :
    ∀ (R : Finset α) (x : α → ℝ), R.card = q * k → 0 < ∑ i ∈ R, x i →
      (q * k - 1).choose (k - 1) ≤
        ((R.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card := by
  induction q, hq using Nat.le_induction with
  | base =>
    intro R x hR hpos
    rw [one_mul] at hR
    have hmem : R ∈ (R.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Subset.rfl, hR⟩, le_of_lt hpos⟩
    have hc : 1 ≤ ((R.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card :=
      Finset.card_pos.mpr ⟨R, hmem⟩
    simpa [Nat.choose_self] using hc
  | succ q' hq' ih =>
    intro R x hR hpos
    let P := R.powersetCard k
    let G := P.filter (fun S => 0 ≤ ∑ i ∈ S, x i)
    let B := P.filter (fun S => ¬ 0 ≤ ∑ i ∈ S, x i)
    have hGB : G.card + B.card = ((q' + 1) * k).choose k := by
      have h := card_filter_add_card_filter_not_eq P (fun S => 0 ≤ ∑ i ∈ S, x i)
      simpa [P, G, B, Finset.card_powersetCard, hR] using h
    -- Lower bound from each bad `S ∈ B` via IH on `R \ S`
    have hlow_S : ∀ S ∈ B, (q' * k - 1).choose (k - 1) ≤ (G.filter (fun T => Disjoint S T)).card := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSP, hSneg⟩
      rcases Finset.mem_powersetCard.mp hSP with ⟨hSR, hSc⟩
      have hRS_card : (R \ S).card = q' * k := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSR, hR, hSc, Nat.add_mul, one_mul, Nat.add_sub_cancel]
      have hRS_pos : 0 < ∑ i ∈ R \ S, x i := by
        have hsplit := Finset.sum_sdiff_eq_sub (f := x) hSR
        linarith
      have hih := ih (R \ S) x hRS_card hRS_pos
      have hsub : ((R \ S).powersetCard k).filter (fun T => 0 ≤ ∑ i ∈ T, x i) ⊆
          G.filter (fun T => Disjoint S T) := by
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTP, hTnn⟩
        rcases Finset.mem_powersetCard.mp hTP with ⟨hTRS, hTc⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hTnn⟩, ?_⟩
        · exact Finset.mem_powersetCard.mpr ⟨hTRS.trans sdiff_subset, hTc⟩
        · rw [Finset.disjoint_left]
          intro z hzS hzT
          exact (Finset.mem_sdiff.mp (hTRS hzT)).2 hzS
      exact hih.trans (Finset.card_le_card hsub)
    -- Upper bound from each good `T ∈ G`
    have hup_T : ∀ T ∈ G, (B.filter (fun S => Disjoint S T)).card ≤ (q' * k).choose k := by
      intro T hT
      rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1 with ⟨hTR, hTc⟩
      have hsub : B.filter (fun S => Disjoint S T) ⊆ (R \ T).powersetCard k := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSB, hST⟩
        rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSB).1 with ⟨hSR, hSc⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, hSc⟩
        intro z hzS
        exact Finset.mem_sdiff.mpr ⟨hSR hzS, Finset.disjoint_left.mp hST hzS⟩
      have hRT_card : (R \ T).card = q' * k := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTR, hR, hTc, Nat.add_mul, one_mul, Nat.add_sub_cancel]
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powersetCard, hRT_card])
    -- Bipartite double-count between B and G
    have hswap : ∑ S ∈ B, (G.filter (fun T => Disjoint S T)).card =
        ∑ T ∈ G, (B.filter (fun S => Disjoint S T)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hineq1 : B.card * (q' * k - 1).choose (k - 1) ≤ G.card * (q' * k).choose k := by
      calc B.card * (q' * k - 1).choose (k - 1)
        _ = ∑ _S ∈ B, (q' * k - 1).choose (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ S ∈ B, (G.filter (fun T => Disjoint S T)).card := Finset.sum_le_sum hlow_S
        _ = ∑ T ∈ G, (B.filter (fun S => Disjoint S T)).card := hswap
        _ ≤ ∑ _T ∈ G, (q' * k).choose k := Finset.sum_le_sum hup_T
        _ = G.card * (q' * k).choose k := by rw [Finset.sum_const, smul_eq_mul]
    have hqk_pos : 1 ≤ q' * k := Nat.mul_le_mul hq' hk
    have hk_le_qk : k ≤ q' * k := by simpa using Nat.mul_le_mul_right k hq'
    have hch_pos : 0 < (q' * k - 1).choose (k - 1) :=
      Nat.choose_pos (Nat.sub_le_sub_right hk_le_qk 1)
    have hmul_id : k * (q' * k).choose k = (q' * k) * (q' * k - 1).choose (k - 1) :=
      mul_choose_eq_mul_choose_pred (q' * k) k hqk_pos hk
    have hB_le : B.card ≤ q' * G.card := by
      have hm1 : (k * B.card) * (q' * k - 1).choose (k - 1) ≤
          (k * (q' * G.card)) * (q' * k - 1).choose (k - 1) := by
        calc (k * B.card) * (q' * k - 1).choose (k - 1)
          _ = k * (B.card * (q' * k - 1).choose (k - 1)) := by ring
          _ ≤ k * (G.card * (q' * k).choose k) := Nat.mul_le_mul_left k hineq1
          _ = G.card * (k * (q' * k).choose k) := by ring
          _ = G.card * ((q' * k) * (q' * k - 1).choose (k - 1)) := by rw [hmul_id]
          _ = (k * (q' * G.card)) * (q' * k - 1).choose (k - 1) := by ring
      have hm2 : k * B.card ≤ k * (q' * G.card) := Nat.le_of_mul_le_mul_right hm1 hch_pos
      exact Nat.le_of_mul_le_mul_left hm2 (by omega)
    have htot_le : ((q' + 1) * k).choose k ≤ (q' + 1) * G.card := by
      have : G.card + B.card ≤ (q' + 1) * G.card := by
        calc G.card + B.card ≤ G.card + q' * G.card := Nat.add_le_add_left hB_le _
          _ = (q' + 1) * G.card := by ring
      omega
    have hq1_pos : 1 ≤ (q' + 1) * k := Nat.mul_le_mul (by omega : 1 ≤ q' + 1) hk
    have hmul_id2 : k * ((q' + 1) * k).choose k =
        ((q' + 1) * k) * ((q' + 1) * k - 1).choose (k - 1) :=
      mul_choose_eq_mul_choose_pred ((q' + 1) * k) k hq1_pos hk
    have hm3 : ((q' + 1) * k) * ((q' + 1) * k - 1).choose (k - 1) ≤ ((q' + 1) * k) * G.card := by
      calc ((q' + 1) * k) * ((q' + 1) * k - 1).choose (k - 1)
        _ = k * ((q' + 1) * k).choose k := hmul_id2.symm
        _ ≤ k * ((q' + 1) * G.card) := Nat.mul_le_mul_left k htot_le
        _ = ((q' + 1) * k) * G.card := by ring
    exact Nat.le_of_mul_le_mul_left hm3 (by omega)

/-- Lemma 4.1 (set version): any `T` of size `m < n - 1` with `∑ i ∈ T, x i < 0` (when `∑ i, x i = 0`)
extends to `W ⊇ T` of size `m + 1` with `∑ i ∈ W, x i < 0`. -/
lemma exists_insert_neg_sum {n : ℕ} {W : Finset (Fin n)} (hWn : W.card + 1 < n)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) (hneg : ∑ i ∈ W, x i < 0) :
    ∃ j ∉ W, ∑ i ∈ insert j W, x i < 0 := by
  by_contra! hall
  have hcard : (univ \ W).card = n - W.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hsum_ins : ∑ j ∈ univ \ W, (∑ i ∈ insert j W, x i) =
      ((n - W.card - 1 : ℕ) : ℝ) * (∑ i ∈ W, x i) := by
    have hcongr : ∀ j ∈ univ \ W, ∑ i ∈ insert j W, x i = x j + ∑ i ∈ W, x i := by
      intro j hj
      exact Finset.sum_insert (Finset.mem_sdiff.mp hj).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    have hcomp : ∑ j ∈ univ \ W, x j = -(∑ i ∈ W, x i) := by
      have hsplit := Finset.sum_sdiff_eq_sub (f := x) (subset_univ W)
      linarith [hx]
    have hn1 : ((n - W.card - 1 : ℕ) : ℝ) = ((n - W.card : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n - W.card)]
      simp
    rw [hcomp, hn1]
    ring
  have hge0 : 0 ≤ ∑ j ∈ univ \ W, (∑ i ∈ insert j W, x i) :=
    Finset.sum_nonneg fun j hj => hall j (Finset.mem_sdiff.mp hj).2
  have hpos_coeff : (0 : ℝ) < ((n - W.card - 1 : ℕ) : ℝ) := by
    have : 0 < n - W.card - 1 := by omega
    exact_mod_cast this
  have hlt0 : ((n - W.card - 1 : ℕ) : ℝ) * (∑ i ∈ W, x i) < 0 :=
    mul_neg_of_pos_of_neg hpos_coeff hneg
  linarith

/-- Iterated extension of a negative `k`-subset `T` to `U ⊇ T` of size `k + r` (`k + r < n`). -/
lemma exists_superset_card_neg_sum {n k : ℕ} (T : Finset (Fin n)) (hTk : T.card = k)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) (hneg : ∑ i ∈ T, x i < 0) :
    ∀ r : ℕ, k + r < n → ∃ U : Finset (Fin n), T ⊆ U ∧ U.card = k + r ∧ ∑ i ∈ U, x i < 0 := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨T, Subset.rfl, hTk, hneg⟩
  | succ r' ih =>
    intro hlt
    obtain ⟨W, hTW, hWc, hWneg⟩ := ih (by omega)
    obtain ⟨j, hjW, hjneg⟩ := exists_insert_neg_sum (by omega) x hx hWneg
    exact ⟨insert j W, hTW.trans (Finset.subset_insert j W),
      by rw [Finset.card_insert_of_notMem hjW, hWc]; omega, hjneg⟩

/-- CSS14 Lemma 4.6 (`nonnegTset`): if `T` is a `k`-subset of `Fin n` (`1 ≤ k`, `2 * k ≤ n`) with
`∑ i ∈ T, x i < 0` and `∑ i, x i = 0`, then at least `(n - 2 * k).choose (k - 1)` `k`-subsets of
`Fin n` are disjoint from `T` and have nonnegative sum. -/
lemma card_nonneg_disjoint_of_neg_sum {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (T : Finset (Fin n)) (hTk : T.card = k) (x : Fin n → ℝ) (hx : ∑ i, x i = 0)
    (hTneg : ∑ i ∈ T, x i < 0) :
    (n - 2 * k).choose (k - 1) ≤
      (((univ : Finset (Fin n)).powersetCard k).filter
        (fun S => Disjoint S T ∧ 0 ≤ ∑ i ∈ S, x i)).card := by
  let r := n % k
  let m := n / k
  have hmod : r < k := Nat.mod_lt n (by omega)
  have hdiv : k * m + r = n := Nat.div_add_mod n k
  have hm2 : 2 ≤ m := by
    have : 2 * k ≤ k * m + r := by omega
    nlinarith
  have hkr_lt : k + r < n := by nlinarith
  obtain ⟨U, hTU, hUc, hUneg⟩ := exists_superset_card_neg_sum T hTk x hx hTneg r hkr_lt
  let R := univ \ U
  have hR_card : R.card = (m - 1) * k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hUc]
    have : n - (k + r) = (m - 1) * k := by
      have hm1 : (m - 1) * k + k + r = n := by
        calc (m - 1) * k + k + r = m * k + r := by
              rcases m with _ | m'
              · omega
              · simp [Nat.add_mul]
          _ = k * m + r := by ring
          _ = n := hdiv
      omega
    exact this
  have hR_pos : 0 < ∑ i ∈ R, x i := by
    have hsplit := Finset.sum_sdiff_eq_sub (f := x) (subset_univ U)
    linarith [hx]
  have hmul := card_nonneg_powersetCard_mul (q := m - 1) (k := k) (by omega) hk R x hR_card hR_pos
  have hmono : (n - 2 * k).choose (k - 1) ≤ ((m - 1) * k - 1).choose (k - 1) := by
    apply Nat.choose_le_choose (k - 1)
    have : n - (k + r) = (m - 1) * k := by
      rw [← hR_card, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hUc]
    omega
  have hsub : ((R.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)) ⊆
      (((univ : Finset (Fin n)).powersetCard k).filter
        (fun S => Disjoint S T ∧ 0 ≤ ∑ i ∈ S, x i)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSR, hSnn⟩
    rcases Finset.mem_powersetCard.mp hSR with ⟨hsubR, hSc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, ?_, hSnn⟩
    rw [Finset.disjoint_left]
    intro z hzS hzT
    exact (Finset.mem_sdiff.mp (hsubR hzS)).2 (hTU hzT)
  exact (hmono.trans hmul).trans (Finset.card_le_card hsub)

end ManickamMiklosSinghiConjecture
