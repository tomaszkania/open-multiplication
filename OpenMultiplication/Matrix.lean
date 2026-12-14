module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import OpenMultiplication.Convolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

/-!
# The quantitative representation obstruction (Proposition 3.3)

We derive the required finite-dimensional Burnside theorem from Jacobson
density. The matrix argument is stated for any contractive idempotent and
uses the Neumann series in place of a rank computation.
-/

namespace OpenMultiplication

noncomputable section

namespace MatrixObstruction

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

/-- Irreducibility in terms of invariant complex subspaces. -/
def Irreducible (π : G →* (E →L[ℂ] E)) : Prop :=
  ∀ W : Submodule ℂ E, (∀ g : G, ∀ x ∈ W, π g x ∈ W) → W = ⊥ ∨ W = ⊤

private theorem commutant_scalar (R : Subalgebra ℂ (E →L[ℂ] E))
    [IsScalarTower ℂ R E] [IsSimpleModule R E] [Nontrivial E]
    (T : Module.End R E) : ∃ c : ℂ, ∀ x : E, T x = c • x := by
  let F : E →L[ℂ] E := LinearMap.toContinuousLinearMap (T.restrictScalars ℂ)
  obtain ⟨c, hc⟩ := spectrum.nonempty F
  let D := algebraMap ℂ (E →L[ℂ] E) c - F
  have hn : ¬ Function.Injective D := by
    intro hi
    have hs : Function.Surjective D := (LinearMap.injective_iff_surjective
      (f := D.toLinearMap)).mp hi
    exact hc (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi, hs⟩)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨v, hv, hv0⟩ := hn
  have ht : T v = c • v := (sub_eq_zero.mp (show c • v - T v = 0 from hv)).symm
  refine ⟨c, fun x => ?_⟩
  obtain ⟨r, hr⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp
    (inferInstance : IsSimpleModule R E)).2 v hv0 x
  rw [LinearMap.toSpanSingleton_apply] at hr
  rw [← hr, map_smul, ht, smul_comm]

/-- Burnside's conclusion for a finite-dimensional irreducible representation. -/
theorem span_operators [Nontrivial E] (π : G →* (E →L[ℂ] E))
    (hirr : Irreducible π) (P : E →L[ℂ] E) :
    P ∈ Submodule.span ℂ (Set.range π) := by
  classical
  let R := Algebra.adjoin ℂ (Set.range π)
  have ht : IsScalarTower ℂ R E := IsScalarTower.of_algebraMap_smul fun c x => rfl
  have hs : IsSimpleModule R E := by
    apply (isSimpleModule_iff R E).mpr
    constructor
    intro W
    have hW := hirr (W.restrictScalars ℂ) fun g x hx =>
      W.smul_mem (⟨π g, Algebra.subset_adjoin (Set.mem_range_self g)⟩ : R) hx
    rwa [Submodule.restrictScalars_eq_bot_iff, Submodule.restrictScalars_eq_top_iff] at hW
  let D : Module.End (Module.End R E) E :=
    { toFun := P
      map_add' := map_add P
      map_smul' := by
        intro T x
        obtain ⟨c, he⟩ := commutant_scalar R T
        change P (T x) = T (P x)
        rw [he, he, map_smul] }
  let b := Module.finBasis ℂ E
  obtain ⟨r, hr⟩ := jacobson_density D (Finset.univ.image b)
  have he : P.toLinearMap = r.val.toLinearMap := by
    apply b.ext
    intro i
    exact hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hP : P = r.val :=
    ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x
  have hr' : P ∈ R.toSubmodule := hP.symm ▸ (show r.val ∈ R.toSubmodule from r.property)
  unfold R at hr'
  rwa [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq,
    MonoidHom.coe_mrange] at hr'

section Projection

variable {B : Type*} [NormedRing B] [CompleteSpace B]

/-- A rank-free version of the matrix obstruction. If P is a contractive
idempotent and MN is supported in the corner (1−P)BP then small perturbations
of P and 1−P cannot have a nonzero product MN. -/
theorem corner_zero {P M N : B} (hp : P * P = P) (hpn : ‖P‖ ≤ 1)
    (hM : ‖M-P‖ < 1) (hN : ‖N-(1-P)‖ < 1)
    (hl : P * (M*N) = 0) (hr : M*N*P = M*N) : M*N = 0 := by
  have hi : IsUnit (N + P) := by
    have hu : ‖1 - (N+P)‖ < 1 := by
      rw [show 1 - (N+P) = 1-P-N by abel, norm_sub_rev]
      exact hN
    simpa only [Units.val_oneSub, sub_sub_cancel] using (Units.oneSub _ hu).isUnit
  obtain ⟨U, hU⟩ := hi.exists_right_inv
  let X := U * N
  have hX : (N+P)*X = N := by rw [show X = U*N from rfl, ← mul_assoc, hU, one_mul]
  have hMN : (M*N+M)*(P*X) = M*N := by
    rw [← mul_assoc, add_mul, hr, ← mul_add, mul_assoc, hX]
  have hz : P*M*(P*X) = 0 := by
    have h := congrArg (P * ·) hMN
    rw [← mul_assoc, mul_add, hl, zero_add] at h
    exact h
  have hb : ‖P * (P-M)‖ < 1 := by
    apply lt_of_le_of_lt (norm_mul_le _ _)
    rw [norm_sub_rev]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hpn) hM
  have hu : IsUnit (1 - P*(P-M)) := (Units.oneSub _ hb).isUnit
  have h0 : P*X = 0 := by
    apply hu.mul_left_cancel
    rw [mul_zero, sub_mul, one_mul, mul_sub, hp, sub_mul, ← mul_assoc P P, hp, hz,
      sub_zero, sub_self]
  rw [← hMN, h0, mul_zero]

end Projection

/-- Two matrix units from the first two vectors of an orthonormal basis. -/
theorem matrix_units (hd : 2 ≤ Module.finrank ℂ E) :
    ∃ P Z : E →L[ℂ] E, P*P = P ∧ ‖P‖ ≤ 1 ∧ P*Z = 0 ∧ Z*P = Z ∧ Z ≠ 0 := by
  let b := stdOrthonormalBasis ℂ E
  let i : Fin (Module.finrank ℂ E) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℂ E) := ⟨1, by omega⟩
  have hi := b.orthonormal.norm_eq_one i
  have hj := b.orthonormal.norm_eq_one j
  have hij := b.orthonormal.inner_eq_zero (show i ≠ j from fun h =>
    zero_ne_one (congrArg Fin.val h))
  open InnerProductSpace in
    refine ⟨rankOne ℂ (b i) (b i), rankOne ℂ (b j) (b i),
      (isIdempotentElem_rankOne_self hi).eq, ?_, ?_, ?_, ?_⟩
  · rw [InnerProductSpace.norm_rankOne, hi, one_mul]
  · rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
       hij, zero_smul]
  · rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne]
    simp [inner_self_eq_norm_sq_to_K, hi]
  · exact InnerProductSpace.rankOne_ne_zero (norm_ne_zero_iff.mp (by rw [hj]; exact one_ne_zero))
      (norm_ne_zero_iff.mp (by rw [hi]; exact one_ne_zero))

open GroupL1
open scoped lp Classical

section Integrated

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  (π : G →* B) (hπ : ∀ g, ‖π g‖ = 1)

omit [CompleteSpace B] in
include hπ in
theorem weighted_norm (x : ℓ¹(G, ℂ)) :
    HasSum (fun g => ‖x g • π g‖) ‖x‖ := by
  simpa only [norm_smul, hπ, mul_one] using Translation.hasSum_norm x

include hπ in
theorem weighted_summable (x : ℓ¹(G, ℂ)) :
    Summable (fun g => x g • π g) := (weighted_norm π hπ x).summable.of_norm

def sumLinear (hn : ∀ g, ‖π g‖ = 1) : ℓ¹(G, ℂ) →ₗ[ℂ] B where
  toFun x := ∑' g, x g • π g
  map_add' x y := by
    simp only [lp.coeFn_add, Pi.add_apply, add_smul]
    exact (weighted_summable π hn x).tsum_add (weighted_summable π hn y)
  map_smul' c x := by
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_assoc]
    exact (weighted_summable π hn x).tsum_const_smul c

def sumContinuous : ℓ¹(G, ℂ) →L[ℂ] B :=
  (sumLinear π hπ).mkContinuous 1 fun x => by
    rw [one_mul]
    exact (norm_tsum_le_tsum_norm (weighted_norm π hπ x).summable).trans_eq
      (weighted_norm π hπ x).tsum_eq

/-- The integrated representation of the discrete group algebra. -/
def integrated : GroupL1 G →L[ℂ] B :=
  (sumContinuous π hπ).comp (coeff G).toContinuousLinearEquiv.toContinuousLinearMap

theorem integrated_apply (x : GroupL1 G) :
    integrated π hπ x = ∑' g, coeff G x g • π g := rfl

theorem norm_integrated_le (x : GroupL1 G) : ‖integrated π hπ x‖ ≤ ‖x‖ := by
  rw [integrated_apply]
  exact (norm_tsum_le_tsum_norm (weighted_norm π hπ (coeff G x)).summable).trans_eq
    ((weighted_norm π hπ (coeff G x)).tsum_eq.trans ((coeff G).norm_map x))

theorem norm_integrated_sub_le (x y : GroupL1 G) :
    ‖integrated π hπ x - integrated π hπ y‖ ≤ ‖x - y‖ := by
  have h : integrated π hπ x - integrated π hπ y = integrated π hπ (x-y) := by
    rw [sub_eq_iff_eq_add, ← map_add, sub_add_cancel]
  rw [h]
  exact norm_integrated_le π hπ _

theorem integrated_delta (g : G) : integrated π hπ ((masses G).δ g) = π g := by
  rw [integrated_apply, coeff_delta, tsum_eq_single g]
  · rw [Translation.dirac, lp.single_apply_self, one_smul]
  · intro j hj
    rw [Translation.dirac, lp.single_apply_ne _ _ _ hj, zero_smul]

private theorem integrated_delta_mul (g : G) (y : GroupL1 G) :
    integrated π hπ ((masses G).δ g * y) = π g * integrated π hπ y := by
  let e := integrated π hπ
  have h₁ := ((hasSum_delta y).mul_left ((masses G).δ g)).map e e.continuous
  have h₂ := ((hasSum_delta y).map e e.continuous).mul_left (π g)
  refine HasSum.unique h₁ ?_
  refine h₂.congr_fun fun k => ?_
  unfold e
  rw [Function.comp_apply, Function.comp_apply, mul_smul_comm, map_smul, map_smul,
    ← map_mul, integrated_delta, integrated_delta, map_mul, mul_smul_comm]

theorem integrated_mul (x y : GroupL1 G) :
    integrated π hπ (x * y) = integrated π hπ x * integrated π hπ y := by
  let e := integrated π hπ
  have h₁ := ((hasSum_delta x).mul_right y).map e e.continuous
  have h₂ := ((hasSum_delta x).map e e.continuous).mul_right (e y)
  refine HasSum.unique h₁ ?_
  refine h₂.congr_fun fun k => ?_
  unfold e
  rw [Function.comp_apply, Function.comp_apply, smul_mul_assoc, map_smul, map_smul,
    integrated_delta_mul, integrated_delta, smul_mul_assoc]

end Integrated

/-- The algebraic group ring inside ℓ¹(G). -/
def finitePart (G : Type*) [Group G] : Submodule ℂ (GroupL1 G) :=
  Submodule.span ℂ (Set.range (masses G).δ)

theorem lift [Nontrivial E] (π : G →* (E →L[ℂ] E)) (hπ : ∀ g, ‖π g‖ = 1)
    (hirr : Irreducible π) (P : E →L[ℂ] E) :
    ∃ x ∈ finitePart G, integrated π hπ x = P := by
  let F := (integrated π hπ).toLinearMap
  suffices P ∈ (finitePart G).map F from Submodule.mem_map.mp this
  rw [finitePart, Submodule.map_span]
  refine (Submodule.span_mono ?_ : Submodule.span ℂ (Set.range π) ≤ _) (span_operators π hirr P)
  rintro _ ⟨g, rfl⟩
  exact ⟨(masses G).δ g, Set.mem_range_self g, integrated_delta π hπ g⟩

set_option maxHeartbeats 800000 in
/-- Proposition 3.3. A single finite-dimensional irreducible unitary
representation of dimension at least two supplies three fixed elements
of the algebraic group ring witnessing the obstruction. -/
theorem proposition33 (π : G →* (E →L[ℂ] E)) (hu : ∀ g, π g ∈ unitary (E →L[ℂ] E))
    (hirr : Irreducible π) (hd : 2 ≤ Module.finrank ℂ E) :
    ∃ a b z : GroupL1 G, a ∈ finitePart G ∧ b ∈ finitePart G ∧ z ∈ finitePart G ∧
      (∀ s : ℂ, s ≠ 0 → ∀ A B : GroupL1 G, A * B = a * b + s • z →
        1 ≤ max ‖A - a‖ ‖B - b‖) ∧ ¬ AtPair a b := by
  have hn : Nontrivial E := Module.finrank_pos_iff.mp (show 0 < Module.finrank ℂ E by omega)
  have hπ : ∀ g, ‖π g‖ = 1 := fun g => CStarRing.norm_of_mem_unitary (hu g)
  obtain ⟨P, Z, hp, hpn, hPZ, hZP, hZ⟩ := matrix_units hd
  obtain ⟨a, hfa, ha⟩ := lift π hπ hirr P
  obtain ⟨b, hfb, hb⟩ := lift π hπ hirr (1-P)
  obtain ⟨z, hfz, hz⟩ := lift π hπ hirr Z
  have lower : ∀ s : ℂ, s ≠ 0 → ∀ A B : GroupL1 G, A * B = a * b + s • z →
      1 ≤ max ‖A - a‖ ‖B - b‖ := by
    intro s hs A B h
    by_contra! hsmall
    have ha' : ‖integrated π hπ A - P‖ < 1 := by
      rw [← ha]
      exact (norm_integrated_sub_le π hπ _ _).trans_lt (max_lt_iff.mp hsmall).1
    have hb' : ‖integrated π hπ B - (1-P)‖ < 1 := by
      rw [← hb]
      exact (norm_integrated_sub_le π hπ _ _).trans_lt (max_lt_iff.mp hsmall).2
    have hprod : integrated π hπ A * integrated π hπ B = s • Z := by
      rw [← integrated_mul, h, map_add, map_smul, integrated_mul, ha, hb, hz,
        mul_sub, mul_one, hp, sub_self, zero_add]
    have hm := corner_zero hp hpn ha' hb'
      (by rw [hprod, mul_smul_comm, hPZ, smul_zero])
      (by rw [hprod, smul_mul_assoc, hZP])
    exact (smul_ne_zero hs hZ) (hprod.symm.trans hm)
  refine ⟨a, b, z, hfa, hfb, hfz, lower, ?_⟩
  intro hop
  obtain ⟨δ, hδ, hh⟩ := hop 1 zero_lt_one
  have hpos : 0 < ‖z‖ + 1 := by positivity
  obtain ⟨s, hs, hsδ⟩ := exists_between (div_pos hδ hpos)
  have htarget : ‖a * b + (s : ℂ) • z - a * b‖ < δ := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    linarith [(lt_div_iff₀ hpos).mp hsδ]
  obtain ⟨A, B, hA, hB, he⟩ := hh _ htarget
  exact not_le_of_gt (max_lt hA hB) (lower s (Complex.ofReal_ne_zero.mpr hs.ne') A B he)

theorem not_open (π : G →* (E →L[ℂ] E)) (hu : ∀ g, π g ∈ unitary (E →L[ℂ] E))
    (hirr : Irreducible π) (hd : 2 ≤ Module.finrank ℂ E) :
    ¬ OpenMul (GroupL1 G) := by
  obtain ⟨a, b, _, _, _, _, _, h⟩ := proposition33 π hu hirr hd
  exact fun hop => h (hop a b)

end MatrixObstruction
end
end OpenMultiplication
