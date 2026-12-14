module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import OpenMultiplication.Radical
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

/-! # Quasinilpotence of inner derivations

We use a dual form of the approximate eigenvector argument. For a peripheral
spectral value `t` of `T`, the range of `T - tI` on bounded sequences fails to
be dense. Apply this first to the inner derivation. On the quotient by the
closure of the range, left and right multiplication differ by `tI`. Applying the
same argument to right multiplication on this quotient contradicts Lemma 5.1
when `t ≠ 0`. Both steps use the full algebra of bounded sequences. -/

open BoundedContinuousFunction Topology
namespace OpenMultiplication

section Obstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]

private theorem peripheral (T : E →L[ℂ] E) :
    ∃ t ∈ spectrum ℂ T, (↑‖t‖₊ : ENNReal) = spectralRadius ℂ T ∧
      ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ ‖t‖ := by
  obtain ⟨t, ht, he⟩ := spectrum.exists_nnNorm_eq_spectralRadius T
  refine ⟨t, ht, he, fun z hz => ?_⟩
  have h : (↑‖z‖₊ : ENNReal) ≤ ↑‖t‖₊ := by
    rw [he, spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z hz le_rfl
  exact ENNReal.coe_le_coe.mp h

/-- For a peripheral spectral value `t`, the coordinatewise range of `T - tI`
on bounded sequences misses a ball of radius `1/4` centred in the unit ball.
Otherwise a uniform bound on approximate solutions would give uniform
bounds on the resolvent at nearby points, contradicting spectrality. -/
private theorem obstruction (T : E →L[ℂ] E) (t : ℂ) (ht : t ∈ spectrum ℂ T)
    (hmax : ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ ‖t‖) :
    ∃ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) ∧ ∀ (y : ℕ → E) (K : ℝ), (∀ n, ‖y n‖ ≤ K) →
      ¬ ∀ n, ‖x n - (T (y n) - t • y n)‖ ≤ 1/4 := by
  have bad (n : ℕ) : ∃ x : E, ‖x‖ ≤ 1 ∧ ∀ y : E, ‖y‖ ≤ (n:ℝ) + 1 →
      1/4 < ‖x - (T y - t • y)‖ := by
    by_contra! h
    let K := (n : ℝ) + 1
    have hK : 0 < K := by unfold K; positivity
    obtain ⟨z, hz, hz'⟩ : ∃ z : ℂ, ‖t‖ < ‖z‖ ∧ ‖t - z‖ * K < 1 / 4 := by
      have hd : 0 < 1 / 4 / K := by positivity
      by_cases h0 : t = 0
      · refine ⟨((1 / 4 / K / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [h0, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          positivity
        · rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          exact (lt_div_iff₀ hK).mp (half_lt_self hd)
      have hb : t ∈ frontier (Metric.closedBall (0 : ℂ) ‖t‖) := by
        rw [frontier_closedBall _ (norm_ne_zero_iff.mpr h0), Metric.mem_sphere, dist_zero_right]
      rw [frontier_eq_closure_inter_closure] at hb
      obtain ⟨z, hz, hz'⟩ := Metric.mem_closure_iff.mp hb.2 _ hd
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      rw [dist_eq_norm] at hz'
      exact ⟨z, hz, (lt_div_iff₀ hK).mp hz'⟩
    have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - T) := by
      by_contra hh
      exact hz.not_ge (hmax z hh)
    let u := hu.unit
    let R : E →L[ℂ] E := ↑u⁻¹
    have hR : ‖R‖ ≤ ‖R‖ * (1/2) + K := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro x hx
      obtain ⟨y, hy, he⟩ := h x hx.le
      have hE : ‖x + (u : E →L[ℂ] E) y‖ ≤ 1/2 := by
        have eq : x + (u : E →L[ℂ] E) y = x - (T y - t • y) - (t-z) • y := by
          change x + (algebraMap ℂ (E →L[ℂ] E) z - T) y = _
          rw [sub_apply, ContinuousLinearMap.algebraMap_apply, sub_smul]
          abel
        rw [eq]
        apply (norm_sub_le _ _).trans
        rw [norm_smul]
        linarith [mul_le_mul_of_nonneg_left (show ‖y‖ ≤ K from hy) (norm_nonneg (t-z))]
      have hxy : R (x + (u : E →L[ℂ] E) y) = R x + y := by
        rw [map_add, ← mul_apply_eq_comp]
        simp [R]
      have hRy := (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg R))
      rw [hxy] at hRy
      calc
        ‖R x‖ = ‖R x + y - y‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hRy hy)
    have hpos : 0 < ‖R‖ := norm_pos_iff.mpr (Units.ne_zero u⁻¹)
    have hδ : ‖algebraMap ℂ (E →L[ℂ] E) t - T - ↑u‖ < ‖R‖⁻¹ := by
      change ‖algebraMap ℂ (E →L[ℂ] E) t - T - (algebraMap ℂ (E →L[ℂ] E) z - T)‖ < _
      rw [sub_sub_sub_cancel_right, ← map_sub, norm_algebraMap, norm_one, mul_one,
        inv_eq_one_div, lt_div_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left (show ‖R‖ ≤ 2*K by linarith) (norm_nonneg (t-z))]
    exact ht (Units.ofNearby u _ hδ).isUnit
  choose x hx hb using bad
  refine ⟨x, hx, fun y K hy h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt K
  exact (hb n (y n) (by linarith [hy n])).not_ge (h n)

end Obstruction

variable {A : Type*} [NormedRing A]

/- The algebra of bounded sequences inherits direct finiteness. At constant
sequences the openness and approximation hypotheses also pass to this algebra. -/
private theorem seq_finite (hf : DirectlyFinite A) : DirectlyFinite (ℕ →ᵇ A) := by
  intro x y he
  exact BoundedContinuousFunction.ext fun i => hf (x i) (y i)
    (congrArg (fun f : ℕ →ᵇ A => f i) he)

private theorem seq_units (a : A) (ha : a ∈ closure {u : A | IsUnit u}) :
    const ℕ a ∈ closure {u : ℕ →ᵇ A | IsUnit u} := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨x, hx, h⟩ := Metric.mem_closure_iff.mp ha _ (half_pos hε)
  obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp hx
  refine ⟨const ℕ x, isUnit_iff_exists.mpr ⟨const ℕ y, BoundedContinuousFunction.ext fun _ => hxy,
    BoundedContinuousFunction.ext fun _ => hyx⟩, ?_⟩
  rw [dist_eq_norm] at h ⊢
  exact lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun _ => h.le)
    (half_lt_self hε)

private theorem seq_pair (a b : A) (hop : AtPair a b) :
    AtPair (const ℕ a) (const ℕ b) := by
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := hop _ (half_pos hε)
  refine ⟨δ, hδ, fun c hc => ?_⟩
  have hc' (i : ℕ) : Factors a b (c i) (ε/2) (ε/2) :=
    he (c i) ((norm_coe_le_norm (c - const ℕ a * const ℕ b) i).trans_lt hc)
  unfold Factors at hc'
  choose x y hx hy heq using hc'
  let X := ofNormedAddCommGroup x continuous_of_discreteTopology (ε/2 + ‖a‖)
    (fun i => (norm_le_norm_sub_add (x i) a).trans (add_le_add_left (hx i).le _))
  let Y := ofNormedAddCommGroup y continuous_of_discreteTopology (ε/2 + ‖b‖)
    (fun i => (norm_le_norm_sub_add (y i) b).trans (add_le_add_left (hy i).le _))
  exact ⟨X, Y,
    lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun i => (hx i).le)
      (half_lt_self hε),
    lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun i => (hy i).le)
      (half_lt_self hε),
    BoundedContinuousFunction.ext heq⟩

variable [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

/-- Apply Lemma 5.1 modulo the closed left ideal generated by `b`. -/
private theorem dense_sum (hf : DirectlyFinite A) (b : A)
    (ha' : b - 1 ∈ closure {u : A | IsUnit u}) (hb' : b ∈ closure {u : A | IsUnit u})
    (hop : AtPair (b - 1) b) (x : A) :
    ∃ y z : A, ‖x - ((b-1) * y + z * b)‖ < 1 / 4 := by
  let I := Ideal.span ({b} : Set A)
  let L : Ideal A := I.topologicalClosure
  have : IsClosed (L : Set A) := I.isClosed_topologicalClosure
  obtain ⟨y, hy⟩ : ∃ y : A, x - (b-1) * y ∈ L := by
    by_cases hp : L = ⊤
    · exact ⟨0, by rw [hp]; trivial⟩
    have hb : b ∈ L := I.le_topologicalClosure (Ideal.subset_span (by simp))
    obtain ⟨S, hS⟩ := (quotient_action_invertible_at_pair L hp b hb hf ha' hb' hop).exists_right_inv
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective L (S (Submodule.Quotient.mk x))
    refine ⟨y, (Submodule.Quotient.mk_eq_zero L).mp ?_⟩
    change L.mkQ (x - (b-1) * y) = _
    rw [map_sub]
    change Submodule.Quotient.mk x - quotientAction L (b-1) (Submodule.Quotient.mk y) = 0
    rw [hy, ← mul_apply_eq_comp, hS, one_apply_eq_self, sub_self]
  change x - (b-1) * y ∈ closure (I : Set A) at hy
  obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.mp hy (1/4) (by norm_num)
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hw
  refine ⟨y, z, ?_⟩
  rw [dist_eq_norm] at hw'
  rw [← sub_sub]
  exact hw'

section Derivation
omit [NormOneClass A] [CompleteSpace A]

/-- The bounded derivation induced by an element of the algebra. -/
noncomputable def innerDerivation (a : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A a - (ContinuousLinearMap.mul ℂ A).flip a

@[simp] theorem innerDerivation_apply (a x : A) : innerDerivation a x = a * x - x * a :=
  rfl

/-- Right multiplication by an element descends to any closed invariant subspace quotient. -/
private theorem right_action (a : A) (J : Submodule ℂ A) (hinv : ∀ x ∈ J, x * a ∈ J) :
    ∃ S : (A ⧸ J) →L[ℂ] (A ⧸ J), ∀ x, S (J.mkQ x) = J.mkQ (x * a) := by
  let R := (ContinuousLinearMap.mul ℂ A).flip a
  let L := J.mkQ.comp R.toLinearMap
  have hL : J ≤ L.ker := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero J).mpr (hinv x hx)
  let S := J.liftQ L hL
  have hS : Continuous S := by
    rw [J.isQuotientMap_mkQ.continuous_iff]
    exact J.mkQL.continuous.comp R.continuous
  exact ⟨⟨S, hS⟩, fun _ => rfl⟩

private theorem commutator_quotient (a : A) (t : ℂ)
    (J : Submodule ℂ A)
    (hJ : J = (innerDerivation a - t • (1 : A →L[ℂ] A)).toLinearMap.range.topologicalClosure) :
    ∃ S : (A ⧸ J) →L[ℂ] (A ⧸ J), (∀ x, S (J.mkQ x) = J.mkQ (x * a)) ∧
      ∀ x, J.mkQ (a * x) = S (J.mkQ x) + t • J.mkQ x := by
  let T := innerDerivation a - t • (1 : A →L[ℂ] A)
  let M := T.toLinearMap.range
  have hT (x : A) : T x ∈ J := by rw [hJ]; exact M.le_topologicalClosure ⟨x, rfl⟩
  have hinv : ∀ x ∈ J, x * a ∈ J := by
    have hc : IsClosed (J : Set A) := by rw [hJ]; exact M.isClosed_topologicalClosure
    have hsub : closure (M : Set A) ⊆ (fun x => x * a) ⁻¹' (J : Set A) := by
      apply closure_minimal _ (hc.preimage (continuous_id.mul continuous_const))
      rintro _ ⟨y, rfl⟩
      change (a * y - y * a - t • y) * a ∈ J
      rw [sub_mul, sub_mul, smul_mul_assoc, mul_assoc a]
      exact hT (y * a)
    intro x hx
    rw [hJ] at hx
    exact hsub hx
  obtain ⟨S, hS⟩ := right_action a J hinv
  refine ⟨S, hS, fun x => ?_⟩
  have he : J.mkQ (a * x - x * a - t • x) = 0 := (Submodule.Quotient.mk_eq_zero J).mpr (hT x)
  rw [map_sub, map_sub, map_smul] at he
  rw [hS]
  exact sub_eq_zero.mp (by rw [← sub_sub]; exact he)

/-- On the quotient the two summands reduce to a single operator
`S - sI` applied to the scaled sum of the two arguments. -/
private theorem scalar_sum (a : A) (J : Submodule ℂ A) (S : (A ⧸ J) →L[ℂ] (A ⧸ J))
    (t s : ℂ) (ht : t ≠ 0) (hR : ∀ x, S (J.mkQ x) = J.mkQ (x * a))
    (hL : ∀ x, J.mkQ (a * x) = S (J.mkQ x) + t • J.mkQ x) (y z : A) :
    let b := t⁻¹ • (a - s • (1 : A))
    J.mkQ ((b-1) * y + z * b) =
      S (t⁻¹ • J.mkQ (y + z)) - s • (t⁻¹ • J.mkQ (y + z)) := by
  dsimp only
  rw [map_add, sub_mul, one_mul, smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_sub, mul_smul_comm, mul_one]
  rw [map_sub, map_smul, map_sub, map_smul, map_smul, map_sub, map_smul, hL, ← hR z,
    map_smul, map_add, map_add]
  rw [smul_comm s t⁻¹, smul_add s, smul_add t⁻¹, smul_sub, smul_add, inv_smul_smul₀ ht,
    smul_sub, smul_add]
  abel

end Derivation

/-- If the range is not dense, choose a peripheral spectral value `s` of
right multiplication on the quotient. Lift the obstructing sequence to a
bounded sequence in the algebra and apply Lemma 5.1 at `(b-1,b)`. -/
private theorem commutator_dense (hf : DirectlyFinite A) (a : A) (t : ℂ) (ht : t ≠ 0)
    (hp : ∀ s : ℂ, let b := t⁻¹ • (a - s • (1:A))
                   (b - 1 ∈ closure {u : A | IsUnit u}) ∧ (b ∈ closure {u : A | IsUnit u}) ∧
                   AtPair (b - 1) b) :
    (innerDerivation a - t • (1 : A →L[ℂ] A)).toLinearMap.range.topologicalClosure = ⊤ := by
  let T := innerDerivation a - t • (1 : A →L[ℂ] A)
  let J := T.toLinearMap.range.topologicalClosure
  by_contra hJ
  have hnt : Nontrivial (A ⧸ J) := Submodule.Quotient.nontrivial_iff.mpr hJ
  have hcls : IsClosed (J : Set A) := T.toLinearMap.range.isClosed_topologicalClosure
  obtain ⟨S, hR, hL⟩ := commutator_quotient a t J rfl
  obtain ⟨s, hs, _, hmax⟩ := peripheral S
  obtain ⟨x, hx, bad⟩ := obstruction S s hs hmax
  have xl (i : ℕ) : ∃ w : A, J.mkQ w = x i ∧ ‖w‖ ≤ 2 := by
    obtain ⟨w, hw, hw'⟩ := Submodule.Quotient.norm_mk_lt (x i) (show (0:ℝ) < 1 by norm_num)
    exact ⟨w, hw, by linarith [hx i]⟩
  choose w hw hw' using xl
  let W := ofNormedAddCommGroup w continuous_of_discreteTopology 2 hw'
  let b := t⁻¹ • (a - s • (1 : A))
  obtain ⟨ha', hb', hop⟩ := hp s
  obtain ⟨y, z, hyz⟩ := dense_sum (seq_finite hf) (const ℕ b) (seq_units (b-1) ha')
    (seq_units b hb') (seq_pair (b-1) b hop) W
  apply bad (fun i => t⁻¹ • J.mkQ (y i + z i)) (‖t⁻¹‖ * ‖y+z‖)
  · intro i
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((Submodule.Quotient.norm_mk_le J (y i + z i)).trans
      (norm_coe_le_norm (y + z) i)) (norm_nonneg _)
  · intro i
    rw [← hw i, ← scalar_sum a J S t s ht hR hL (y i) (z i), ← map_sub]
    apply (Submodule.Quotient.norm_mk_le J _).trans
    exact (norm_coe_le_norm (W - ((const ℕ b - 1) * y + z * const ℕ b)) i).trans hyz.le

/-- Proposition 7.1. Open multiplication forces every inner derivation to be
quasinilpotent in the Banach algebra of bounded linear operators. -/
theorem proposition_7_1 (hop : OpenMul A) (a : A) :
    spectralRadius ℂ (innerDerivation a) = 0 := by
  have hnt : Nontrivial A := ⟨0, 1, fun h => by
    have := congrArg norm h
    simp at this⟩
  obtain ⟨t, ht, he, hmax⟩ := peripheral (innerDerivation a)
  by_cases ht0 : t = 0
  · rw [← he, ht0, nnNorm_zero, ENNReal.coe_zero]
  have hd := dense_of_zero_open (A := A) (fun x y _ => hop x y)
  have hf := seq_finite (directlyFinite_of_dense hd)
  have hD := commutator_dense hf (const ℕ a) t ht0 (by
    intro s
    let b := t⁻¹ • (a - s • (1 : A))
    exact ⟨seq_units (b-1) (hd _), seq_units b (hd _), seq_pair (b-1) b (hop _ _)⟩)
  obtain ⟨x, hx, bad⟩ := obstruction (innerDerivation a) t ht hmax
  let X := ofNormedAddCommGroup x continuous_of_discreteTopology 1 hx
  let T := innerDerivation (const ℕ a) - t • (1 : (ℕ →ᵇ A) →L[ℂ] (ℕ →ᵇ A))
  have hX : X ∈ T.toLinearMap.range.topologicalClosure := by rw [hD]; trivial
  change X ∈ closure (T.toLinearMap.range : Set (ℕ →ᵇ A)) at hX
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hX (1/4) (by norm_num)
  rw [dist_eq_norm] at hy
  exact False.elim (bad y ‖y‖ (norm_coe_le_norm y) fun i =>
    (norm_coe_le_norm (X - T y) i).trans hy.le)

/-- The equivalent limit in operator norm, by Gelfand's formula. -/
theorem innerDerivation_root_tendsto_zero (hop : OpenMul A) (a : A) :
    Filter.Tendsto (fun n : ℕ => ‖innerDerivation a ^ n‖ ^ (1 / n : ℝ))
      Filter.atTop (𝓝 0) := by
  have h := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (innerDerivation a)
  rw [proposition_7_1 hop] at h
  have ht := (ENNReal.tendsto_toReal_zero_iff (fun _ => ENNReal.ofReal_ne_top)).mpr h
  simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using ht

end OpenMultiplication
