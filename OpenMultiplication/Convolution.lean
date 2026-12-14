module

public import OpenMultiplication.GroupNonabelian
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-!
# The complex convolution algebra of a discrete group

We realise the group algebra as the commutant of the right translations on
ℓ¹(G,ℂ). Evaluation at the point mass at the identity gives a linear isometric
equivalence onto the full ℓ¹ space. Under this equivalence operator composition
is ordinary discrete convolution.
-/

namespace OpenMultiplication

open scoped ENNReal lp Classical

noncomputable section

namespace Translation

variable {G : Type*} [Group G]

/-- Pull-back along a permutation of the index set preserves the ℓ¹ norm. -/
def permute (e : Equiv.Perm G) : ℓ¹(G, ℂ) →ₗᵢ[ℂ] ℓ¹(G, ℂ) where
  toFun x := ⟨fun g => x (e g), by
    apply (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).mpr
    exact e.summable_iff.mpr ((lp.memℓp x).summable (by simp))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by simp), lp.norm_eq_tsum_rpow (by simp) x]
    exact congrArg (· ^ (1 / (1 : ℝ≥0∞).toReal))
      (e.tsum_eq (fun g => ‖x g‖ ^ (1 : ℝ≥0∞).toReal))

/-- Right translation sending the point mass at 1 to that at g. -/
def right (g : G) : ℓ¹(G, ℂ) →L[ℂ] ℓ¹(G, ℂ) :=
  (permute (Equiv.mulRight g⁻¹)).toContinuousLinearMap

/-- Left translation by g. -/
def left (g : G) : ℓ¹(G, ℂ) →L[ℂ] ℓ¹(G, ℂ) :=
  (permute (Equiv.mulLeft g⁻¹)).toContinuousLinearMap

theorem right_apply (g : G) (x : ℓ¹(G, ℂ)) (k : G) :
    right g x k = x (k * g⁻¹) := rfl

theorem left_apply (g : G) (x : ℓ¹(G, ℂ)) (k : G) :
    left g x k = x (g⁻¹ * k) := rfl

theorem commute (g k : G) : right k * left g = left g * right k := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun i => ?_)
  change x (g⁻¹ * (i * k⁻¹)) = x (g⁻¹ * i * k⁻¹)
  rw [mul_assoc]

theorem left_one : left (1 : G) = 1 := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun i => ?_)
  change x ((1 : G)⁻¹ * i) = x i
  simp

theorem left_mul (g k : G) : left (g * k) = left g * left k := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun i => ?_)
  change x ((g * k)⁻¹ * i) = x (k⁻¹ * (g⁻¹ * i))
  rw [mul_inv_rev, mul_assoc]

/-- The basis vector at g. -/
def dirac (g : G) : ℓ¹(G, ℂ) := lp.single 1 g 1

omit [Group G] in
theorem dirac_norm (g : G) : ‖dirac g‖ = 1 := by
  rw [dirac, lp.norm_single (by simp), norm_one]

theorem left_at_one (g : G) : left g (dirac 1) = dirac g := by
  refine lp.ext (funext fun i => ?_)
  change dirac (1 : G) (g⁻¹ * i) = dirac g i
  by_cases hi : i = g
  · subst i
    simp [dirac]
  · have hn : g⁻¹ * i ≠ 1 := by simpa [inv_mul_eq_one, eq_comm] using hi
    rw [dirac, dirac, lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hi]

theorem right_at_one (g : G) : right g (dirac 1) = dirac g := by
  refine lp.ext (funext fun i => ?_)
  change dirac (1 : G) (i * g⁻¹) = dirac g i
  by_cases hi : i = g
  · subst i
    simp [dirac]
  · have hn : i * g⁻¹ ≠ 1 := by simpa [mul_inv_eq_one] using hi
    rw [dirac, dirac, lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hi]

omit [Group G] in
theorem smul_dirac (a : ℂ) (g : G) : a • dirac g = lp.single 1 g a := by
  rw [dirac, ← lp.single_smul, smul_eq_mul, mul_one]

omit [Group G] in
theorem hasSum_dirac (x : ℓ¹(G, ℂ)) : HasSum (fun g => x g • dirac g) x := by
  simp_rw [smul_dirac]
  exact lp.hasSum_single (by simp) x

omit [Group G] in
theorem hasSum_norm (x : ℓ¹(G, ℂ)) : HasSum (fun g => ‖x g‖) ‖x‖ := by
  simpa using lp.hasSum_norm (by simp) x

end Translation

/-- The convolution operators on ℓ¹(G,ℂ), equivalently the operators
that commute with every right translation. -/
abbrev GroupL1 (G : Type*) [Group G] :=
  ↥(Subalgebra.centralizer ℂ (Set.range (@Translation.right G _)))

namespace GroupL1

open Translation
variable {G : Type*} [Group G]

instance : NormedRing (GroupL1 G) :=
  inferInstanceAs (NormedRing ↥(Subalgebra.centralizer ℂ (Set.range (@Translation.right G _))))

instance : NormedAlgebra ℂ (GroupL1 G) :=
  inferInstanceAs (NormedAlgebra ℂ ↥(Subalgebra.centralizer ℂ (Set.range (@Translation.right G _))))

instance : CompleteSpace (GroupL1 G) := by
  let s := Set.range (@Translation.right G _)
  let d := Subalgebra.centralizer ℂ s
  have hc : IsClosed (d : Set (ℓ¹(G, ℂ) →L[ℂ] ℓ¹(G, ℂ))) := Set.isClosed_centralizer s
  exact IsClosed.completeSpace_coe

theorem action_dirac (T : GroupL1 G) (g : G) :
    T.val (dirac g) = right g (T.val (dirac 1)) := by
  have he : right g * T.val = T.val * right g :=
    (Subalgebra.mem_centralizer_iff ℂ).mp T.property _ ⟨g, rfl⟩
  rw [← right_at_one g, ← mul_apply_eq_comp, ← he, mul_apply_eq_comp]

/-- The operator norm is attained at the point mass at the identity. -/
theorem norm_at_one (T : GroupL1 G) : ‖T.val (dirac 1)‖ = ‖T‖ := by
  apply le_antisymm
  · change ‖T.val (dirac 1)‖ ≤ ‖T.val‖
    simpa only [dirac_norm, mul_one] using T.val.le_opNorm (dirac 1)
  · apply T.val.opNorm_le_bound (norm_nonneg _)
    intro x
    refine ((hasSum_dirac x).map T.val T.val.continuous).norm_le_of_bounded
      ((Translation.hasSum_norm x).mul_left _) ?_
    intro g
    change ‖T.val (x g • dirac g)‖ ≤ ‖T.val (dirac 1)‖ * ‖x g‖
    rw [map_smul, norm_smul, action_dirac T g]
    have hn (z : ℓ¹(G, ℂ)) : ‖right g z‖ = ‖z‖ := (permute (Equiv.mulRight g⁻¹)).norm_map z
    rw [hn, mul_comm]

instance : NormOneClass (GroupL1 G) where
  norm_one := by rw [← norm_at_one]; exact dirac_norm (1 : G)

/-- The coefficient map before proving surjectivity. -/
def evalIdentity (G : Type*) [Group G] : GroupL1 G →ₗᵢ[ℂ] ℓ¹(G, ℂ) where
  toFun T := T.val (dirac 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := norm_at_one

/-- Left translations act as point masses. -/
def delta (G : Type*) [Group G] : G →* GroupL1 G where
  toFun g := ⟨left g, (Subalgebra.mem_centralizer_iff ℂ).mpr (by
    rintro _ ⟨k, rfl⟩
    exact Translation.commute g k)⟩
  map_one' := Subtype.ext left_one
  map_mul' g k := Subtype.ext (left_mul g k)

theorem eval_delta (g : G) : evalIdentity G (delta G g) = dirac g := left_at_one g

section Abstract
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
variable (e : A →ₗᵢ[ℂ] ℓ¹(G, ℂ)) (d : G →* A) (he : ∀ g, e (d g) = dirac g)
include he

theorem sum_law (s : Finset G) (f : G → ℂ) :
    ‖∑ g ∈ s, f g • d g‖ = ∑ g ∈ s, ‖f g‖ := by
  rw [← e.norm_map, map_sum]
  simp only [map_smul, he, smul_dirac]
  simpa using lp.norm_sum_single (E := fun _ : G => ℂ) (p := 1) (by simp) f s

theorem eval_onto [CompleteSpace A] : Function.Surjective e := by
  intro x
  have hc := e.isometry.isClosedEmbedding.isClosed_range
  apply hc.mem_of_tendsto (hasSum_dirac x)
  refine Filter.Eventually.of_forall fun s => ?_
  refine ⟨∑ g ∈ s, x g • d g, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [map_smul, he]

end Abstract

/-- The point masses in the concrete convolution algebra have the required
multiplication law and the exact sum norm on every finite support. -/
def masses (G : Type*) [Group G] : PointMasses G (GroupL1 G) where
  δ := delta G
  norm_sum := sum_law (evalIdentity G) (delta G) eval_delta

/-- A linear isometry onto the full ℓ¹ space, given by evaluation at δ₁. -/
def coeff (G : Type*) [Group G] : GroupL1 G ≃ₗᵢ[ℂ] ℓ¹(G, ℂ) :=
  LinearIsometryEquiv.ofSurjective (F := GroupL1 G) (E₂ := ℓ¹(G, ℂ)) (evalIdentity G)
    (eval_onto (evalIdentity G) (delta G) eval_delta)

theorem coeff_delta (g : G) : coeff G ((masses G).δ g) = dirac g := eval_delta g

theorem hasSum_delta (T : GroupL1 G) :
    HasSum (fun g => coeff G T g • (masses G).δ g) T := by
  have hs := (hasSum_dirac (coeff G T)).map (coeff G).symm (coeff G).symm.continuous
  rw [LinearIsometryEquiv.symm_apply_apply] at hs
  have he (g : G) : (coeff G).symm (dirac g) = (masses G).δ g :=
    (coeff G).symm_apply_eq.mpr (coeff_delta g).symm
  simpa only [Function.comp_def, map_smul, he] using hs

/-- The expected ℓ¹ norm in coefficient coordinates. -/
theorem norm_eq (T : GroupL1 G) : ‖T‖ = ∑' g, ‖coeff G T g‖ :=
  ((coeff G).norm_map T).symm.trans (Translation.hasSum_norm _).tsum_eq.symm

theorem coeff_norm (T : GroupL1 G) : (∑' g, ‖coeff G T g‖) = ‖T‖ :=
  (norm_eq T).symm

theorem coeff_delta_mul (g k : G) (U : GroupL1 G) :
    coeff G ((masses G).δ g * U) k = coeff G U (g⁻¹ * k) := rfl

/-- Composition is discrete convolution, with the sum converging in ℂ. -/
theorem hasSum_mul (T U : GroupL1 G) (k : G) :
    HasSum (fun g => coeff G T g * coeff G U (g⁻¹ * k)) (coeff G (T * U) k) := by
  let ev := lp.evalCLM ℂ (fun _ : G => ℂ) 1 k
  have ht := ((hasSum_delta T).mul_right U).map (coeff G) (coeff G).continuous
  refine (ht.map ev ev.continuous).congr_fun fun g => ?_
  rw [Function.comp_apply, Function.comp_apply, smul_mul_assoc, map_smul, map_smul]
  exact rfl

theorem coeff_mul (T U : GroupL1 G) (k : G) :
    coeff G (T * U) k = ∑' g, coeff G T g * coeff G U (g⁻¹ * k) :=
  (hasSum_mul T U k).tsum_eq.symm

/-- Finite linear combinations of point masses are dense. -/
theorem dense_span (G : Type*) [Group G] :
    Dense (Submodule.span ℂ (Set.range (masses G).δ) : Set (GroupL1 G)) := by
  intro T
  apply isClosed_closure.mem_of_tendsto (hasSum_delta T)
  refine Filter.Eventually.of_forall fun s => subset_closure ?_
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self g))

theorem expansions (G : Type*) [Group G] : (masses G).Expansions :=
  fun T => ⟨coeff G T, hasSum_delta T⟩

/-- Theorem B for the complex convolution algebra of G. -/
theorem theoremB (hn : ¬ Commutes G) : ¬ OpenMul (GroupL1 G) :=
  OpenMultiplication.theoremB (masses G) hn

/-- Theorem D for the complex convolution algebra of G. -/
theorem theoremD (G : Type*) [Group G] :
    UniformMul (GroupL1 G) ↔ Finite G ∧ Commutes G :=
  (masses G).theoremD (expansions G)

end GroupL1
end
end OpenMultiplication
