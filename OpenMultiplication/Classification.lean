module

public import OpenMultiplication.Defs
public import OpenMultiplication.Prelim
public import OpenMultiplication.Reversible
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public section

/-!
# Unital classification (Theorem E(ii))

We use the circle-extension characterisation of covering dimension at most one
for compact Hausdorff spaces. The converse is proved in
OpenMultiplication.Functions using the phase-extension lemma.
-/

namespace OpenMultiplication

open WeakDual

universe u v

section Transfer
variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]

private theorem map_norm_sub (e : A ≃⋆ₐ[ℂ] B) (x y : A) : ‖e x - e y‖ = ‖x - y‖ := by
  rw [← map_sub, StarAlgEquiv.norm_map]

theorem Factors.mapStarEquiv (e : A ≃⋆ₐ[ℂ] B) {a b c : A} {r s : ℝ}
    (h : Factors a b c r s) : Factors (e a) (e b) (e c) r s := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h
  exact ⟨e x, e y, by rwa [map_norm_sub], by rwa [map_norm_sub], (map_mul e x y).symm⟩

private theorem pull_factor (e : A ≃⋆ₐ[ℂ] B) {a b : A} {δ ε : ℝ}
    (h : ∀ c : A, ‖c - a * b‖ < δ → Factors a b c ε ε)
    (z : B) (hz : ‖z - e a * e b‖ < δ) : Factors (e a) (e b) z ε ε := by
  obtain ⟨c, rfl⟩ := EquivLike.surjective e z
  rw [← map_mul, map_norm_sub] at hz
  exact (h c hz).mapStarEquiv e

theorem OpenMul.mapStarEquiv (e : A ≃⋆ₐ[ℂ] B) (h : OpenMul A) : OpenMul B := by
  intro x y ε hε
  obtain ⟨a, rfl⟩ := EquivLike.surjective e x
  obtain ⟨b, rfl⟩ := EquivLike.surjective e y
  obtain ⟨δ, hδ, ht⟩ := h a b ε hε
  exact ⟨δ, hδ, pull_factor e ht⟩

theorem UniformMul.mapStarEquiv (e : A ≃⋆ₐ[ℂ] B) (h : UniformMul A) : UniformMul B := by
  intro ε hε
  obtain ⟨δ, hδ, ht⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x y
  obtain ⟨a, rfl⟩ := EquivLike.surjective e x
  obtain ⟨b, rfl⟩ := EquivLike.surjective e y
  exact pull_factor e (ht a b)

end Transfer

/-- The extension property of the unit circle, written using complex-valued maps. -/
def DimLEOne (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (S : Set X), IsClosed S → ∀ f : C(S, ℂ), (∀ x : S, ‖f x‖ = 1) →
    ∃ g : C(X, ℂ), (∀ x, ‖g x‖ = 1) ∧ ∀ x : S, g x = f x

/-- Non-vanishing perturbations give a circle-valued extension. First extend
freely by Tietze. Blend with a nearby unit only where the extension is small,
then normalise the resulting nowhere-zero function. -/
theorem dimLEOne_of_open {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (h : OpenMul C(X, ℂ)) : DimLEOne X := by
  intro S hS f hf
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hS f
  cases isEmpty_or_nonempty X with
  | inl he =>
    exact ⟨F, fun x => isEmptyElim x, fun x => isEmptyElim x.val⟩
  | inr hn =>
    have hd := dense_of_zero_open (A := C(X, ℂ)) (fun a b _ => h a b)
    obtain ⟨G, hG, hGF⟩ := Metric.dense_iff.mp hd F (1 / 2) (by norm_num)
    rw [Metric.mem_ball, dist_eq_norm] at hG
    change IsUnit G at hGF
    let t (x : X) := min (1 : ℝ) (max 0 (2 - 2 * ‖F x‖))
    have ht : Continuous t := by unfold t; fun_prop
    let J (x : X) := F x + t x • (G x - F x)
    have hJ : Continuous J := F.continuous.add (ht.smul (G.continuous.sub F.continuous))
    have hne (x : X) : J x ≠ 0 := by
      by_cases hl : ‖F x‖ ≤ 1/2
      · have ht1 : t x = 1 := min_eq_left (le_max_of_le_right (by linarith))
        have hx : G x ≠ 0 := (hGF.map (ContinuousMap.evalAlgHom ℂ ℂ x)).ne_zero
        simpa [J, ht1] using hx
      · have ht0 : 0 ≤ t x := le_min zero_le_one (le_max_left _ _)
        have hdist : ‖G x - F x‖ < 1 / 2 :=
          lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (G - F) x) hG
        have hsmall : ‖J x - F x‖ < 1 / 2 := by
          unfold J
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)) hdist
        intro hz
        rw [hz, zero_sub, norm_neg] at hsmall
        exact hl hsmall.le
    refine ⟨⟨fun x => ‖J x‖⁻¹ • J x,
      (hJ.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hne x))).smul hJ⟩, ?_, ?_⟩
    · intro x
      change ‖‖J x‖⁻¹ • J x‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))]
    · intro x
      have hFx : F x = f x := DFunLike.congr_fun hF x
      have hx : J x = f x := by simp [J, t, hFx, hf x]
      change ‖J x‖⁻¹ • J x = f x
      rw [hx, hf x, inv_one, one_smul]

/-- The function-space condition in Theorem E(ii). -/
def HasDimOneModel (A : Type u) [CStarAlgebra A] : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X),
    DimLEOne X ∧ Nonempty (A ≃⋆ₐ[ℂ] C(X, ℂ))

open scoped IsMulCommutative in
/-- Obtain the function-space representation unconditionally by combining E(i)
with the Gelfand representation and the circle-extension argument. -/
theorem OpenMul.hasDimOneModel {A : Type u} [CStarAlgebra A]
    (h : OpenMul A) : HasDimOneModel A := by
  have hc : Commutes A := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact fun _ _ => Subsingleton.elim _ _
    · exact reversible_iff_commutes.mp (reversible_of_zero_open fun a b _ => h a b)
  let _ : IsMulCommutative A := IsMulCommutative.of_comm hc
  let e := gelfandStarTransform A
  exact ⟨characterSpace ℂ A, inferInstance, inferInstance, inferInstance,
    dimLEOne_of_open (h.mapStarEquiv e), ⟨e⟩⟩

end OpenMultiplication
