module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-!
Evaluation of absolutely summable coefficients at circle-valued characters.
The convolution identity uses a change of variables on the product group.
The uniform approximation uses a single finite truncation for all characters.
-/

namespace OpenMultiplication

variable {G : Type*} [Group G]

/-- Evaluation of the Fourier series of a function on a discrete group. -/
noncomputable def fourier (f : G → ℂ) (χ : G →* Circle) : ℂ :=
  ∑' x, f x * (χ x : ℂ)

private theorem summable_char {f : G → ℂ} (hf : Summable (fun x => ‖f x‖))
    (χ : G →* Circle) : Summable (fun x => ‖f x * (χ x : ℂ)‖) := by
  simpa only [norm_mul, Circle.norm_coe, mul_one] using hf

theorem fourier_bound {f : G → ℂ} (hf : Summable (fun x => ‖f x‖))
    (χ : G →* Circle) : ‖fourier f χ‖ ≤ ∑' x, ‖f x‖ := by
  simpa only [fourier, norm_mul, Circle.norm_coe, mul_one] using
    norm_tsum_le_tsum_norm (summable_char hf χ)

theorem fourier_sub {f g : G → ℂ} (hf : Summable (fun x => ‖f x‖))
    (hg : Summable (fun x => ‖g x‖)) (χ : G →* Circle) :
    fourier (fun x => f x - g x) χ = fourier f χ - fourier g χ := by
  simpa only [fourier, sub_mul] using
    (summable_char hf χ).of_norm.tsum_sub (summable_char hg χ).of_norm

theorem fourier_approx {f : G → ℂ} (hf : Summable (fun x => ‖f x‖))
    {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset G, ∀ χ : G →* Circle, ‖(∑ x ∈ S, f x * (χ x : ℂ)) - fourier f χ‖ < ε := by
  obtain ⟨S, hS⟩ :=
    ((tendsto_tsum_compl_atTop_zero (fun x => ‖f x‖)).eventually_lt_const he).exists
  refine ⟨S, fun χ => ?_⟩
  have hs := summable_char hf χ
  rw [fourier, ← hs.of_norm.sum_add_tsum_compl (s := S), sub_add_cancel_left, norm_neg]
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm ?_) ?_
  · exact hs.subtype _
  · simp only [norm_mul, Circle.norm_coe, mul_one]
    exact hS

/-- Character evaluation takes convolution to multiplication, even for
noncommutative groups. -/
theorem fourier_convolution {f g : G → ℂ} (hf : Summable (fun x => ‖f x‖))
    (hg : Summable (fun x => ‖g x‖)) (χ : G →* Circle) :
    fourier f χ * fourier g χ = fourier (fun x => ∑' y, f y * g (y⁻¹ * x)) χ := by
  let F := fun z : G × G => (f z.1 * (χ z.1 : ℂ)) * (g z.2 * (χ z.2 : ℂ))
  have hs : Summable F := summable_mul_of_summable_norm
    (f := fun x => f x * (χ x : ℂ)) (g := fun y => g y * (χ y : ℂ))
    (summable_char hf χ) (summable_char hg χ)
  let e : G × G ≃ G × G := (Equiv.prodComm G G).trans
    (Equiv.prodShear (Equiv.refl G) (fun y : G => Equiv.mulLeft y⁻¹))
  have he : Summable (F ∘ e) := e.summable_iff.mpr hs
  calc
    fourier f χ * fourier g χ = ∑' z, F z :=
      tsum_mul_tsum_of_summable_norm
        (f := fun x => f x * (χ x : ℂ)) (g := fun y => g y * (χ y : ℂ))
        (summable_char hf χ) (summable_char hg χ)
    _ = ∑' z, (F ∘ e) z := (e.tsum_eq F).symm
    _ = ∑' x, ∑' y, (F ∘ e) (x, y) := he.tsum_prod
    _ = fourier (fun x => ∑' y, f y * g (y⁻¹ * x)) χ := by
      unfold fourier
      apply tsum_congr
      intro x
      rw [← tsum_mul_right]
      apply tsum_congr
      intro y
      change f y * (χ y : ℂ) * (g (y⁻¹ * x) * (χ (y⁻¹ * x) : ℂ)) = _
      rw [mul_mul_mul_comm, ← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]

theorem fourier_prod {f g : G → ℂ} (hf : Summable (fun x => ‖f x‖))
    (hg : Summable (fun x => ‖g x‖)) (w : G) (c : ℂ) [DecidableEq G]
    (h : ∀ x, ∑' y, f y * g (y⁻¹ * x) = if x = w then c else 0)
    (χ : G →* Circle) : fourier f χ * fourier g χ = c * (χ w : ℂ) := by
  rw [fourier_convolution hf hg, fourier]
  simp only [h, ite_mul, zero_mul]
  exact tsum_ite_eq w (fun x => c * (χ x : ℂ))

end OpenMultiplication
