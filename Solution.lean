/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MMSQuadratic.Defs
import MMSQuadratic.MainTheorem

@[expose] public section

namespace ManickamMiklosSinghiConjecture

theorem manickam_miklos_singhi_conjecture.variants.quadratic (n k : ℕ) (hk : 1 ≤ k)
    (hn : 8 * k ^ 2 ≤ n) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x :=
  mms_quadratic_proof n k hk hn x hx

end ManickamMiklosSinghiConjecture
