module

public import OpenMultiplication.Atomic
public import OpenMultiplication.Fourier
public import OpenMultiplication.Wiener
public import OpenMultiplication.Axes

@[expose] public section

/-! # The constant and moving classes used in Theorem A -/

open Filter Topology
open scoped lp ENNReal Classical
namespace OpenMultiplication.GroupL1

noncomputable section

variable {G : Type*} [Group G]

def family (a : ℕ → GroupL1 G) (n : ℕ) (g : G) := coeff G (a n) g

theorem family_bound {a : ℕ → GroupL1 G} {R : ℝ} (ha : ∀ n, ‖a n‖ ≤ R) :
    L1Bound (family a) R := by
  intro n
  exact ⟨(Translation.hasSum_norm (coeff G (a n))).summable, (coeff_norm _).trans_le (ha n)⟩

theorem family_near {a : ℕ → GroupL1 G} {b : GroupL1 G} {r : ℝ}
    (ha : ∀ n, ‖a n - b‖ < r) : L1Bound (family a) (r + ‖b‖) :=
  family_bound fun n => (norm_le_norm_sub_add (a n) b).trans
    (add_le_add_left (ha n).le _)

theorem family_diff {a : ℕ → GroupL1 G} {b : GroupL1 G} {r : ℝ}
    (ha : ∀ n, ‖a n - b‖ < r) :
    L1Bound (fun n y => family a n y - coeff G b y) r := by
  have he : (fun n y => family a n y - coeff G b y) = family (fun n => a n - b) := by
    funext n y
    rfl
  rw [he]
  exact family_bound fun n => (ha n).le

variable (U : Ultrafilter ℕ)

def diagonal (G : Type*) [Group G] : G →* Germ U.toFilter G where
  toFun := Germ.const
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The diagonal copy carries all the mass of a constant class. -/
theorem atom_diagonal (a : GroupL1 G) (χ : Germ U.toFilter G →* Circle) :
    (∑' x, atom U (family (fun _ => a)) x * (χ x : ℂ)) =
    ∑' x, coeff G a x * (χ (diagonal U G x) : ℂ) := by
  let f := family (fun _ => a)
  have hf : L1Bound f ‖a‖ := family_bound fun _ => le_rfl
  have he (x : G) : atom U f (diagonal U G x) = coeff G a x :=
    tendsto_nhds_unique (atom_tendsto U f hf (fun _ => x)) tendsto_const_nhds
  have hi : Function.Injective (diagonal U G) := fun _ _ h => Germ.const_inj.mp h
  rw [← hi.tsum_eq]
  · exact tsum_congr fun x => congrArg (· * (χ (diagonal U G x) : ℂ)) (he x)
  · intro x hx
    by_contra hn
    induction x using Germ.inductionOn with
    | _ g =>
      have hz : Tendsto (fun n => f n (g n)) U.toFilter (𝓝 0) := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        have small := (Translation.hasSum_norm (coeff G a)).summable.tendsto_cofinite_zero
        have hcf : Tendsto g U.toFilter cofinite := by
          rw [Tendsto, le_cofinite_iff_eventually_ne]
          simp only [eventually_map]
          intro z
          apply Ultrafilter.eventually_not.mpr
          intro hg
          exact hn ⟨z, (Germ.coe_eq.mpr hg).symm⟩
        filter_upwards [Metric.tendsto_nhds.mp (small.comp hcf) ε hε] with n hh
        simpa [f, family, Function.comp_def] using hh
      have hh := tendsto_nhds_unique (atom_tendsto U f hf g) hz
      exact hx (by change atom U f g * _ = 0; rw [hh, zero_mul])

/-- Fourier evaluation of an ultralimit is controlled on each fibre
by the original uniform norm bound. -/
theorem atom_near {a : ℕ → GroupL1 G} {b : GroupL1 G} {r : ℝ}
    (ha : ∀ n, ‖a n - b‖ < r) (χ : Germ U.toFilter G →* Circle) :
    ‖fourier (atom U (family a)) χ - fourierEval (χ.comp (diagonal U G)) b‖ ≤ r := by
  let f := family a
  let g := family (fun _ => b)
  have hf : L1Bound f (r + ‖b‖) := family_near ha
  have hg : L1Bound g ‖b‖ := family_bound fun _ => le_rfl
  have hd : L1Bound (fun n y => f n y - g n y) r := family_diff ha
  have h := atom_bound U _ hd
  rw [atom_sub U f g hf hg] at h
  have h0 := (fourier_bound h.1 χ).trans h.2
  rw [fourier_sub (atom_bound U f hf).1 (atom_bound U g hg).1] at h0
  have he : fourier (atom U g) χ = fourierEval (χ.comp (diagonal U G)) b :=
    atom_diagonal U b χ
  rw [he] at h0
  exact h0

/-- Transfer a moving point mass with a varying scalar. Only convergence of
the scalar along the chosen ultrafilter is needed. -/
theorem atom_product_limit [DecidableEq (Germ U.toFilter G)]
    {a b : ℕ → GroupL1 G} {M N : ℝ} (ha : L1Bound (family a) M)
    (hb : L1Bound (family b) N) (w : ℕ → G) {c : ℕ → ℂ} {c₀ : ℂ}
    (hc : Tendsto c U.toFilter (𝓝 c₀))
    (h : ∀ n, a n * b n = c n • (masses G).δ (w n)) (x : Germ U.toFilter G) :
    ∑' y, atom U (family a) y * atom U (family b) (y⁻¹*x) =
      if x = (w : Germ U.toFilter G) then c₀ else 0 := by
  induction x using Germ.inductionOn with
  | _ u =>
    have he (n : ℕ) :
        (∑' y, family a n y * family b n (y⁻¹ * u n)) =
          if u n = w n then c n else 0 := by
      unfold family
      rw [← coeff_mul, h]
      change c n * coeff G ((masses G).δ (w n)) (u n) = _
      rw [coeff_delta, Translation.dirac]
      by_cases hw : u n = w n
      · rw [hw, lp.single_apply_self, mul_one, ite_eq_left rfl]
      · rw [lp.single_apply_ne _ _ _ hw, mul_zero, ite_eq_right hw]
    by_cases hw : (u : Germ U.toFilter G) = (w : Germ U.toFilter G)
    · rw [ite_eq_left hw]
      apply tendsto_nhds_unique_of_eventuallyEq (atom_convolution U _ _ ha hb u) hc
      filter_upwards [Germ.coe_eq.mp hw] with n hn
      exact (he n).trans (ite_eq_left hn)
    · rw [ite_eq_right hw]
      apply tendsto_nhds_unique_of_eventuallyEq (atom_convolution U _ _ ha hb u)
        tendsto_const_nhds
      have hne : ¬ (u =ᶠ[U.toFilter] w) := fun h' => hw (Germ.coe_eq.mpr h')
      filter_upwards [Ultrafilter.eventually_not.mpr hne] with n hn
      exact (he n).trans (ite_eq_right hn)

/-- The factorisation of a moving point mass survives on the ultrapower. -/
theorem atom_product [DecidableEq (Germ U.toFilter G)]
    {a b : ℕ → GroupL1 G} {M N : ℝ} (ha : L1Bound (family a) M)
    (hb : L1Bound (family b) N) (w : ℕ → G) (c : ℂ)
    (h : ∀ n, a n * b n = c • (masses G).δ (w n)) (x : Germ U.toFilter G) :
    ∑' y, atom U (family a) y * atom U (family b) (y⁻¹*x) =
      if x = (w : Germ U.toFilter G) then c else 0 :=
  atom_product_limit U ha hb w tendsto_const_nhds h x

end
end OpenMultiplication.GroupL1
