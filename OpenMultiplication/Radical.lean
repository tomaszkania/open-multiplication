module

public import OpenMultiplication.Module
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Simple modules and the Jacobson radical (Theorem F)

We work with the left representation on the normed quotient by a maximal
left ideal. Once the ideal annihilates this module, each element outside
the ideal acts invertibly. Applying non-emptiness of the spectrum in the
operator algebra shows that every operator in the representation is scalar.
This is the Gelfand–Mazur argument without forming a quotient ring.
-/

open Filter Topology
namespace OpenMultiplication

universe u

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]

/- The noncommutative left action on a quotient is contractive. -/
omit [NormedAlgebra ℂ A] in
theorem quotient_bound (L : Ideal A) (a : A) (x : A ⧸ L) :
    ‖a • x‖ ≤ ‖a‖ * ‖x‖ := by
  have lim : Tendsto (fun ε : ℝ => ‖a‖ * (‖x‖ + ε)) (𝓝[>] 0) (𝓝 (‖a‖ * ‖x‖)) := by
    simpa only [ContinuousWithinAt, add_zero] using
      (show Continuous (fun ε : ℝ => ‖a‖ * (‖x‖ + ε)) from
        continuous_const.mul (continuous_const.add continuous_id)).continuousWithinAt
          (s := Set.Ioi 0) (x := 0)
  apply ge_of_tendsto lim
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  obtain ⟨z, rfl, hz⟩ := Submodule.Quotient.norm_mk_lt x (show 0 < ε from hε)
  rw [← Submodule.Quotient.mk_smul]
  apply (Submodule.Quotient.norm_mk_le L _).trans
  exact (norm_mul_le a z).trans (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _))

/-- The left action on the quotient by a left ideal. -/
noncomputable def quotientAction (L : Ideal A) :
    A →ₐ[ℂ] ((A ⧸ L) →L[ℂ] (A ⧸ L)) where
  toFun a := (Algebra.lsmul ℂ ℂ (A ⧸ L) a).mkContinuous ‖a‖ (quotient_bound L a)
  map_one' := ContinuousLinearMap.ext fun x => one_smul A x
  map_zero' := ContinuousLinearMap.ext fun x => zero_smul A x
  map_add' a b := ContinuousLinearMap.ext fun x => add_smul a b x
  map_mul' a b := ContinuousLinearMap.ext fun x => mul_smul a b x
  commutes' z := ContinuousLinearMap.ext fun x => algebraMap_smul A z x

private theorem act_mk (L : Ideal A) (a x : A) :
    quotientAction L a (Submodule.Quotient.mk x) = Submodule.Quotient.mk (a * x) := rfl

private theorem act_one (L : Ideal A) (a : A) :
    quotientAction L a (Submodule.Quotient.mk 1) = Submodule.Quotient.mk a := by
  rw [act_mk, mul_one]

variable [NormOneClass A] [CompleteSpace A]
/-- Lemma 5.1 for the quotient action, with only local openness at the indicated pair. -/
theorem quotient_action_invertible_at_pair (L : Ideal A) [IsClosed (L : Set A)]
    (hp : L ≠ ⊤) (b : A) (hb : b ∈ L) (hf : DirectlyFinite A)
    (ha' : b - 1 ∈ closure {u : A | IsUnit u}) (hb' : b ∈ closure {u : A | IsUnit u})
    (hop : AtPair (b - 1) b) : IsUnit (quotientAction L (b - 1)) := by
  have : Nontrivial (A ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hp
  refine cyclic_invertible_at_pair (quotientAction L)
    (fun a => (quotientAction L a).opNorm_le_bound (norm_nonneg _) (quotient_bound L a))
    (Submodule.Quotient.mk 1) ?_ ?_ b ?_ hf ha' hb' hop
  · exact (Submodule.Quotient.norm_mk_le L (1 : A)).trans (norm_one.le)
  · intro x hx
    obtain ⟨s, hs, hs'⟩ := Submodule.Quotient.norm_mk_lt x (show (0 : ℝ) < 1 by norm_num)
    exact ⟨s, by linarith, (act_one L s).trans hs⟩
  · rw [act_one, Submodule.Quotient.mk_eq_zero]
    exact hb

private theorem quotient_test (h : OpenMul A) (L : Ideal A) [hm : L.IsMaximal]
    (b : A) (hb : b ∈ L) : IsUnit (quotientAction L (b - 1)) := by
  have hd := dense_of_zero_open (A := A) (fun x y _ => h x y)
  exact quotient_action_invertible_at_pair L hm.ne_top b hb (directlyFinite_of_dense hd)
    (hd _) (hd _) (h _ _)


theorem maximal_two_sided (h : OpenMul A) (L : Ideal A) [hm : L.IsMaximal] :
    L.IsTwoSided := by
  constructor
  intro l x hl
  by_contra hlx
  obtain ⟨d, i, hi, hdi⟩ := hm.exists_inv hlx
  let b := x * d * l
  have hb : b ∈ L := L.mul_mem_left _ hl
  have hbx : (b - 1) * x ∈ L := by
    have e : (b - 1) * x = -(x * i) := by
      unfold b
      rw [sub_mul, one_mul, mul_assoc (x * d), mul_assoc x]
      calc
        _ = x * (d * (l * x) - 1) := by rw [mul_sub, mul_one]
        _ = _ := by rw [← hdi, sub_add_cancel_left, mul_neg]
    rw [e]
    exact L.neg_mem (L.mul_mem_left _ hi)
  obtain ⟨T, _, ht⟩ := isUnit_iff_exists.mp (quotient_test h L b hb)
  have he : (Submodule.Quotient.mk x : A ⧸ L) = 0 := by
    calc
      _ = (T * quotientAction L (b - 1)) (Submodule.Quotient.mk x) := by rw [ht]; rfl
      _ = 0 := by rw [mul_apply_eq_comp, act_mk,
        (Submodule.Quotient.mk_eq_zero L).mpr hbx, map_zero]
  exact hlx (L.mul_mem_left _ ((Submodule.Quotient.mk_eq_zero L).mp he))

omit [CompleteSpace A] [NormOneClass A] in
private theorem act_mem (L : Ideal A) [hL : L.IsTwoSided] {a : A} (ha : a ∈ L) :
    quotientAction L a = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L x
  rw [act_mk]
  exact (Submodule.Quotient.mk_eq_zero L).mpr (hL.mul_mem_of_left z ha)

omit [CompleteSpace A] [NormOneClass A] in
private theorem act_left_inverse (L : Ideal A) [hm : L.IsMaximal] [L.IsTwoSided]
    (a : A) (ha : a ∉ L) : ∃ b : A, quotientAction L b * quotientAction L a = 1 := by
  obtain ⟨b, i, hi, he⟩ := hm.exists_inv ha
  have e := congrArg (quotientAction L) he
  rw [map_add, map_mul, act_mem L hi, add_zero, map_one] at e
  exact ⟨b, e⟩

omit [CompleteSpace A] [NormOneClass A] in
private theorem act_unit (L : Ideal A) [hm : L.IsMaximal] [L.IsTwoSided]
    (a : A) (ha : a ∉ L) : IsUnit (quotientAction L a) := by
  have : Nontrivial (A ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hm.ne_top
  obtain ⟨b, hb⟩ := act_left_inverse L a ha
  have hb' : b ∉ L := by
    intro he
    rw [act_mem L he, zero_mul] at hb
    exact zero_ne_one hb
  obtain ⟨c, hc⟩ := act_left_inverse L b hb'
  have ea : quotientAction L c = quotientAction L a := by
    calc
      _ = quotientAction L c * (quotientAction L b * quotientAction L a) := by rw [hb, mul_one]
      _ = _ := by rw [← mul_assoc, hc, one_mul]
  rw [ea] at hc
  exact isUnit_iff_exists.mpr ⟨quotientAction L b, hc, hb⟩

/-- Each element acts by a scalar on each simple quotient. -/
theorem acts_by_scalars (h : OpenMul A) (L : Ideal A) [hm : L.IsMaximal] (a : A) :
    ∃ z : ℂ, algebraMap ℂ A z - a ∈ L := by
  have : L.IsTwoSided := maximal_two_sided h L
  have : Nontrivial (A ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hm.ne_top
  obtain ⟨z, hz⟩ := spectrum.nonempty (quotientAction L a)
  refine ⟨z, ?_⟩
  by_contra he
  have hu := act_unit L _ he
  rw [map_sub, AlgHom.commutes] at hu
  exact spectrum.mem_iff.mp hz hu

/-- Theorem F, first assertion. -/
theorem maximal_codimension_one (h : OpenMul A) (L : Ideal A) [hm : L.IsMaximal] :
    Module.finrank ℂ (A ⧸ L) = 1 := by
  have h1 : (Submodule.Quotient.mk 1 : A ⧸ L) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, ← Ideal.eq_top_iff_one]
    exact hm.ne_top
  apply (finrank_eq_one_iff_of_ne_zero' _ h1).mpr
  intro x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective L x
  obtain ⟨z, hz⟩ := acts_by_scalars h L a
  have e := (Submodule.Quotient.mk_eq_zero L).mpr hz
  rw [Submodule.Quotient.mk_sub, sub_eq_zero, Algebra.algebraMap_eq_smul_one,
    Submodule.Quotient.mk_smul] at e
  exact ⟨z, e⟩

/-- Theorem F, second assertion. The radical here is Mathlib's intersection of
all maximal left ideals, with no commutativity assumption on the ring. -/
theorem commutator_mem_jacobson (h : OpenMul A) (a b : A) :
    a * b - b * a ∈ Ring.jacobson A := by
  apply Submodule.mem_sInf.mpr
  intro L hL
  have hm : Ideal.IsMaximal L := Ideal.isMaximal_def.mpr hL
  have ts : Ideal.IsTwoSided L := maximal_two_sided h L
  obtain ⟨z, hz⟩ := acts_by_scalars h L a
  have hm' := L.sub_mem (Ideal.mul_mem_left L b hz) (ts.mul_mem_of_left b hz)
  rw [mul_sub, sub_mul, Algebra.commutes, sub_sub_sub_cancel_left] at hm'
  exact hm'

theorem commutes_of_jacobson_bot (h : OpenMul A) (h0 : Ring.jacobson A = ⊥) :
    Commutes A := by
  intro a b
  have hab := commutator_mem_jacobson h a b
  rw [h0, Ideal.mem_bot, sub_eq_zero] at hab
  exact hab

/-- Theorem F. Maximal left ideals have codimension one, all commutators
lie in the Jacobson radical, and semisimplicity implies commutativity. -/
theorem theoremF (h : OpenMul A) :
    (∀ L : Ideal A, L.IsMaximal → Module.finrank ℂ (A ⧸ L) = 1) ∧
    (∀ a b : A, a * b - b * a ∈ Ring.jacobson A) ∧
    (Ring.jacobson A = ⊥ → Commutes A) := by
  exact ⟨fun L hm => maximal_codimension_one h L,
    commutator_mem_jacobson h, commutes_of_jacobson_bot h⟩

end OpenMultiplication
