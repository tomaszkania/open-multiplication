module

public import OpenMultiplication.Torus
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Endpoint estimates for Theorem A

At the extremal radius a disc may touch zero. The non-zero product
keeps both truncated factors away from the point of tangency.
-/

namespace OpenMultiplication

/-- The closed-disc step of Lemma A.1. The endpoint of each segment is
non-zero since it is a value of the transform of an invertible element. -/
theorem hasContinuousLog_of_closed_disc {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℂ} {u : ℂ} (hf : Continuous f) (hn : ∀ x, f x ≠ 0)
    (hu : ∀ x, ‖f x - u‖ ≤ ‖u‖) : HasContinuousLog f := by
  apply hasContinuousLog_of_chord (u := u) hf
  exact fun x => (hu x).trans_lt (lt_add_of_pos_right _ (norm_pos_iff.mpr (hn x)))

/-- The estimate after truncation. When the error in the product is less
than half the target modulus, both factors exceed the truncation tolerance. -/
theorem truncation_lower {x y w : ℂ} {M N ε : ℝ} (he : 0 < ε)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ N) (hs : ε * (N + M) < ‖w‖ / 2)
    (herr : ‖x*y - w‖ < ‖w‖ / 2) : ε < ‖x‖ ∧ ε < ‖y‖ := by
  have h : ‖w‖ / 2 < ‖x‖ * ‖y‖ := by
    have hu := norm_le_norm_sub_add w (x*y)
    rw [norm_sub_rev, norm_mul] at hu
    linarith
  have hm := (norm_nonneg _).trans hx
  have hn := (norm_nonneg _).trans hy
  constructor
  · by_contra! hsmall
    exact h.not_ge ((mul_le_mul hsmall (hy.trans (le_add_of_nonneg_right hm))
      (norm_nonneg _) he.le).trans hs.le)
  · by_contra! hsmall
    rw [mul_comm] at h
    exact h.not_ge ((mul_le_mul hsmall (hx.trans (le_add_of_nonneg_left hn))
      (norm_nonneg _) he.le).trans hs.le)

end OpenMultiplication
