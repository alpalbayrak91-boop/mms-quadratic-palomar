/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Manickam-Miklos-Singhi Conjecture: Target Definition

Copied verbatim from `FormalConjectures/Paper/ManickamMiklosSinghiConjecture.lean` in
`google-deepmind/formal-conjectures` with identical imports to `Challenge.lean`.
-/

open Finset

namespace ManickamMiklosSinghiConjecture

/-- The number of `k`-element subsets of `Fin n` on which the real weights `x` have
nonnegative sum. -/
noncomputable def nonnegSubsetCount (n k : ℕ) (x : Fin n → ℝ) : ℕ :=
  ((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i) |>.card

end ManickamMiklosSinghiConjecture
