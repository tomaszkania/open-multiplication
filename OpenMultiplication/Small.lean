module

public import OpenMultiplication.Radical
public import OpenMultiplication.Kernels

@[expose] public section

/-!
# Finite-dimensional commutator span

We use a simple left quotient followed by a simple right quotient of the
commutator ideal. The two character actions on the resulting quotient
turn the commutator into an alternating bilinear map with a product rule.
-/

open Filter Topology MulOpposite
namespace OpenMultiplication
namespace Small
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
variable [NormOneClass A] [CompleteSpace A]

/-- Pass to a simple quotient of the finitely generated left module `I/L`.
By Theorem F the action on this quotient is scalar. -/
private theorem left_character (hop : OpenMul A) (I L : Ideal A) [Module.Finite A I]
    (hlt : L < I) : ∃ φ : A →ₐ[ℂ] ℂ, RingHom.ker φ * I ⊔ L < I := by
  let L' := Submodule.comap I.subtype L
  have hn : L' ≠ ⊤ := by
    intro he
    apply hlt.not_ge
    intro x hx
    change (⟨x,hx⟩ : I) ∈ L'
    rw [he]; exact Submodule.mem_top
  obtain ⟨J,hJ,hL⟩ := (eq_top_or_exists_le_coatom L').resolve_left hn
  obtain ⟨v,_,hv⟩ := Set.not_subset.mp (show ¬ (↑(⊤ : Submodule A I) : Set I) ⊆ J from
    fun h => hJ.ne_top (top_unique h))
  let M : Ideal A := Submodule.comap (LinearMap.toSpanSingleton A I v) J
  have hm : M.IsMaximal := by
    apply Ideal.isMaximal_def.mpr
    apply (Submodule.isCoatom_comap_or_eq_top (LinearMap.toSpanSingleton A I v) hJ).resolve_right
    intro he
    have h : (1 : A) ∈ M := (M.eq_top_iff_one.mp he)
    change (1 : A) • v ∈ J at h
    exact hv (one_smul A v ▸ h)
  have ht := maximal_two_sided hop M
  have : Nontrivial (A ⧸ M) := Submodule.Quotient.nontrivial_iff.mpr hm.ne_top
  have hs : Function.Surjective (Algebra.ofId ℂ (A ⧸ M)) := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z, hz⟩ := acts_by_scalars hop M a
    exact ⟨z, Ideal.Quotient.eq.mpr hz⟩
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ M)) ⟨(algebraMap ℂ (A ⧸ M)).injective, hs⟩
  let φ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M)
  have hspan : J ⊔ Submodule.span A {v} = ⊤ := by
    apply hJ.lt_iff.mp
    exact lt_of_le_not_ge le_sup_left (fun h => hv (h (Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_singleton v)))))
  have hk : RingHom.ker φ * I ⊔ L ≤ J.map I.subtype := by
    refine sup_le (Ideal.mul_le.mpr ?_) ?_
    · intro a ha b hb
      change e.symm (Ideal.Quotient.mk M a) = 0 at ha
      rw [e.symm_apply_eq, map_zero, Ideal.Quotient.eq_zero_iff_mem] at ha
      have hh : (⟨b,hb⟩ : I) ∈ J ⊔ Submodule.span A {v} := by rw [hspan]; exact Submodule.mem_top
      obtain ⟨j,hj,t,ht',he⟩ := Submodule.mem_sup.mp hh
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht'
      refine ⟨a • (⟨b,hb⟩ : I), ?_, rfl⟩
      rw [← he, smul_add, smul_smul]
      exact J.add_mem (J.smul_mem a hj) (show a*c ∈ M from M.mul_mem_right c ha)
    · exact fun x hx => ⟨⟨x,hlt.le hx⟩, hL hx, rfl⟩
  refine ⟨φ, lt_of_le_not_ge (sup_le Ideal.mul_le_right hlt.le) ?_⟩
  intro hi
  obtain ⟨w,hw,he⟩ := hk (hi v.property)
  exact hv ((show w = v from Subtype.ext he) ▸ hw)

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
private theorem opp_open (hop : OpenMul A) : OpenMul Aᵐᵒᵖ := by
  intro a b ε hε
  obtain ⟨δ,hd,h⟩ := hop b.unop a.unop ε hε
  refine ⟨δ,hd,fun c hc => ?_⟩
  obtain ⟨x,y,hx,hy,hxy⟩ := h c.unop hc
  exact ⟨op y,op x,hy,hx, congrArg op hxy⟩

private def oppIdeal (I : Ideal A) [I.IsTwoSided] : Ideal Aᵐᵒᵖ where
  carrier := {x | x.unop ∈ I}
  zero_mem' := I.zero_mem
  add_mem' := fun hx hy => I.add_mem hx hy
  smul_mem' := fun a _ hx => I.mul_mem_right a.unop hx

omit [NormOneClass A] [CompleteSpace A] in
private theorem fg_span (V : Submodule ℂ A) (hV : V.FG) :
    Module.Finite A (Ideal.span (V : Set A)) := by
  rw [Module.Finite.iff_fg]
  obtain ⟨S,hS,h⟩ := Submodule.fg_def.mp hV
  refine Submodule.fg_def.mpr ⟨S,hS,?_⟩
  rw [← h]
  exact (Submodule.span_span_of_tower ℂ A S).symm

/-- For a derivation between two characters, factor small scalar
perturbations of `y*p`. Reversing the scalar coefficients in the
product rule gives a relation which persists in the limit. -/
private theorem cross (hop : OpenMul A) (φ ψ : A →ₐ[ℂ] ℂ)
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [T2Space E]
    [ContinuousSMul ℂ E] [ContinuousAdd E]
    (D : A →ₗ[ℂ] E) (hd : Continuous D) (h1 : D 1 = 0)
    (hm : ∀ a b, D (a * b) = φ a • D b + ψ b • D a)
    (y p : A) (hy : φ y = 0) (hp : ψ p = 0) :
    ψ y • D p + φ p • D y = 0 := by
  by_contra hn
  have hc (χ : A →ₐ[ℂ] ℂ) : Continuous χ :=
    (AddMonoidHomClass.lipschitz_of_bound χ 1 fun a => by
      rw [one_mul]
      exact spectrum.norm_le_norm_of_mem (AlgHom.apply_mem_spectrum χ a)).continuous
  let F : A × A → E := fun x => ψ x.1 • D x.2 + φ x.2 • D x.1
  have hF : Continuous F :=
    ((hc ψ |>.comp continuous_fst).smul (hd.comp continuous_snd)).add
      ((hc φ |>.comp continuous_snd).smul (hd.comp continuous_fst))
  have he : ∀ᶠ x in 𝓝 (y,p), F x ≠ 0 := hF.continuousAt.eventually_ne hn
  obtain ⟨ε,hε,he'⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨δ,hδ,ht⟩ := hop y p ε hε
  obtain ⟨t,ht0,htδ⟩ := exists_between hδ
  obtain ⟨u,v,hu,hv,huv⟩ := ht (y*p + (t : ℂ) • (1 : A)) (by
    rw [add_sub_cancel_left, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht0]; exact htδ)
  apply he' (y := (u,v)) (by rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt hu hv)
  have hφ : φ u * φ v = t := by rw [← map_mul, huv,map_add,map_smul]; simp [hy]
  have hψ : ψ u * ψ v = t := by rw [← map_mul, huv,map_add,map_smul]; simp [hp]
  have hD : φ u • D v + ψ v • D u = 0 := by rw [← hm, huv,map_add,map_smul]; simp [hm,hy,hp,h1]
  apply (smul_eq_zero.mp (show (t : ℂ) • F (u,v) = 0 from ?_)).resolve_left
    (Complex.ofReal_ne_zero.mpr ht0.ne')
  change (t : ℂ) • (ψ u • D v + φ v • D u) = 0
  rw [smul_add, smul_smul, smul_smul,
    show (t : ℂ) * ψ u = φ v * ψ u * φ u from by rw [← hφ]; ring,
    show (t : ℂ) * φ v = φ v * ψ u * ψ v from by rw [← hψ]; ring,
    mul_smul (φ v * ψ u), mul_smul (φ v * ψ u), ← smul_add, hD, smul_zero]

/-- For equal characters every continuous derivation factors through
the first layer of the kernel filtration. For distinct characters
the preceding perturbation argument also reduces each derivation to
one value. In both cases alternation forces vanishing. -/
private theorem kill (hop : OpenMul A) (φ ψ : A →ₐ[ℂ] ℂ)
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [T2Space E]
    [ContinuousSMul ℂ E] [ContinuousAdd E]
    (D : A → A →ₗ[ℂ] E) (hd : ∀ z, Continuous (D z)) (h1 : ∀ z, D z 1 = 0)
    (halt : ∀ z, D z z = 0) (hsk : ∀ z x, D z x = - D x z)
    (hm : ∀ z a b, D z (a * b) = φ a • D z b + ψ b • D z a)
    (z x : A) : D z x = 0 := by
  let M := LinearMap.ker φ.toLinearMap
  have hk : ∀ x : A, x ∈ M ↔ φ x = 0 := fun _ => Iff.rfl
  have he (x : A) : x - φ x • (1:A) ∈ M := by rw [hk]; simp
  suffices hh : ∃ p : A, ∀ z x : A, D z p = 0 → x ∈ M → D z x = 0 by
    obtain ⟨p,hp⟩ := hh
    have hh' (z x : A) (h : D z p = 0) : D z x = 0 := by
      simpa only [map_sub,map_smul,h1,smul_zero,sub_zero] using hp z _ h (he x)
    exact hh' z x (by rw [hsk,hh' p z (halt p),neg_zero])
  by_cases h : φ = ψ
  · subst ψ
    have hs (z x : A) (hx : x ∈ M ^ 2) : D z x = 0 := by
      rw [sq] at hx
      refine Submodule.mul_induction_on (C := fun a => D z a = 0) hx ?_ ?_
      · intro a ha b hb; rw [hm, (hk _).mp ha, (hk _).mp hb, zero_smul, zero_smul, zero_add]
      · intro a b ha hb; rw [map_add, ha, hb, zero_add]
    by_cases hne : (M^2).topologicalClosure = M
    · refine ⟨0,fun z x _ hx => ?_⟩
      rw [← hne] at hx
      exact closure_minimal (s := (↑(M^2) : Set A)) (t := {x | D z x = 0})
        (fun x hx => hs z x hx) (isClosed_eq (hd z) continuous_const) hx
    · obtain ⟨_,p,_,_,hp,_⟩ := kernel_square φ M hk hop hne
      refine ⟨p,fun z x h hx => ?_⟩
      obtain ⟨t,ht⟩ := hp x hx
      simpa only [map_sub, map_smul, h, smul_zero,sub_zero] using hs z _ ht
  · have hne : ∃ a : A, φ a ≠ ψ a := by
      by_contra! h'
      exact h (AlgHom.ext h')
    obtain ⟨a, ha⟩ := hne
    let p := a - algebraMap ℂ A (ψ a)
    have hφ : φ p ≠ 0 := by simpa [p] using sub_ne_zero.mpr ha
    have hψ : ψ p = 0 := by simp [p]
    refine ⟨p,fun z x h hx => ?_⟩
    have ht := cross hop φ ψ (D z) (hd z) (h1 z) (hm z) x p ((hk _).mp hx) hψ
    rw [h,smul_zero, zero_add] at ht
    exact (smul_eq_zero.mp ht).resolve_left hφ

/-- Quotient by the intersection with the commutator span. This
intersection is closed by finite dimensionality, even if `K` is not. -/
private theorem kill_mod (hop : OpenMul A) (φ ψ : A →ₐ[ℂ] ℂ)
    (V K : Submodule ℂ A) [FiniteDimensional ℂ V] (hc : ∀ a b : A, a*b-b*a ∈ V)
    (hl : ∀ a b : A, b ∈ V → a*b - φ a • b ∈ K)
    (hr : ∀ a b : A, b ∈ V → b*a - ψ a • b ∈ K)
    (x z : A) : x*z-z*x ∈ K := by
  let W := V ⊓ K
  have : FiniteDimensional ℂ W := FiniteDimensional.of_injective
    (Submodule.inclusion (show W ≤ V from inf_le_left)) (Submodule.inclusion_injective _)
  have : IsClosed (W : Set A) := W.isClosed_of_finiteDimensional
  let D : A → A →ₗ[ℂ] A ⧸ W := fun z =>
    W.mkQ.comp (LinearMap.mulRight ℂ z - LinearMap.mulLeft ℂ z)
  have hd (z : A) : Continuous (D z) :=
    W.continuous_mkQ.comp ((continuous_id.mul continuous_const).sub (continuous_const.mul continuous_id))
  have h1 (z : A) : D z 1 = 0 := by
    change W.mkQ (1*z-z*1) = 0
    simp
  have halt (z : A) : D z z = 0 := by
    change W.mkQ (z*z-z*z) = 0
    simp
  have hsk (z x : A) : D z x = - D x z := by
    change W.mkQ (x*z-z*x) = - W.mkQ (z*x-x*z)
    rw [← map_neg,neg_sub]
  have hm (z a b : A) : D z (a*b) = φ a • D z b + ψ b • D z a := by
    change W.mkQ (a*b*z-z*(a*b)) = φ a • W.mkQ (b*z-z*b) + ψ b • W.mkQ (a*z-z*a)
    rw [← map_smul,← map_smul, ← map_add, ← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    refine ⟨V.sub_mem (hc _ _) (V.add_mem (V.smul_mem _ (hc _ _)) (V.smul_mem _ (hc _ _))), ?_⟩
    rw [show a*b*z-z*(a*b) - (φ a • (b*z-z*b) + ψ b • (a*z-z*a)) =
      (a*(b*z-z*b) - φ a • (b*z-z*b)) + ((a*z-z*a)*b - ψ b • (a*z-z*a)) from by
        rw [mul_sub, sub_mul, mul_assoc a b z, mul_assoc a z b, mul_assoc z a b]; abel]
    exact K.add_mem (hl _ _ (hc _ _)) (hr _ _ (hc _ _))
  have ht := kill hop φ ψ D hd h1 halt hsk hm z x
  have hz : x*z-z*x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp ht
  exact hz.2

/-- Apply the left-module argument twice, the second time to the
opposite algebra. The resulting quotient has scalar actions on both
sides, so every commutator vanishes there. -/
private theorem kill_ideal (hop : OpenMul A) (V : Submodule ℂ A) [FiniteDimensional ℂ V]
    (hc : ∀ a b : A, a*b-b*a ∈ V)
    (hspan : ∀ K : Submodule ℂ A, (∀ a b : A, a*b-b*a ∈ K) → V ≤ K) :
    Ideal.span (V : Set A) = ⊥ := by
  let I := Ideal.span (V : Set A)
  have hvi : ∀ ⦃x⦄, x ∈ V → x ∈ I := fun _ h => Ideal.subset_span h
  have ht : I.IsTwoSided := by
    constructor
    intro x y hx
    simpa only [add_sub_cancel] using I.add_mem (I.mul_mem_left y hx) (hvi (hc x y))
  let e := opLinearEquiv ℂ (M := A)
  let V' := V.map e.toLinearMap
  have hvi' : (V' : Set Aᵐᵒᵖ) ⊆ oppIdeal I := by
    rintro _ ⟨x,hx,rfl⟩
    exact hvi hx
  have hi : oppIdeal I = Ideal.span (V' : Set Aᵐᵒᵖ) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr hvi')
    intro u hu
    change u.unop ∈ I at hu
    change op u.unop ∈ _
    refine Submodule.span_induction (p := fun x _ => op x ∈ Ideal.span (V' : Set Aᵐᵒᵖ)) ?_ ?_ ?_ ?_ hu
    · exact fun a ha => Ideal.subset_span ⟨a,ha,rfl⟩
    · exact Submodule.zero_mem _
    · exact fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb
    · intro a b _ hb
      change op (a*b) ∈ _
      rw [show a*b = (a*b-b*a) + b*a from (sub_add_cancel _ _).symm,op_add,op_mul]
      exact Submodule.add_mem _ (Ideal.subset_span ⟨_, hc a b,rfl⟩)
        (Ideal.mul_mem_left _ _ hb)
  have hf : V.FG := Module.Finite.iff_fg.mp inferInstance
  have : Module.Finite A I := fg_span V hf
  have : Module.Finite Aᵐᵒᵖ (oppIdeal I) := by rw [hi]; exact fg_span V' (hf.map _)
  by_contra hn
  obtain ⟨φ,hφ⟩ := left_character hop I ⊥ (bot_lt_iff_ne_bot.mpr hn)
  rw [sup_bot_eq] at hφ
  let J := RingHom.ker φ * I
  have hj : oppIdeal J < oppIdeal I := by
    exact lt_of_le_not_ge (fun _ hx => hφ.le hx) (fun h => hφ.not_ge (fun x hx => h (x := op x) hx))
  obtain ⟨χ,hχ⟩ := left_character (opp_open hop) (oppIdeal I) (oppIdeal J) hj
  let U := RingHom.ker χ * oppIdeal I ⊔ oppIdeal J
  let K := Submodule.comap e.toLinearMap (U.restrictScalars ℂ)
  let ψ := AlgHom.ofLinearMap (χ.toLinearMap.comp e.toLinearMap) (map_one χ) (by
    intro x y
    change χ (op (x*y)) = χ (op x) * χ (op y)
    rw [op_mul,map_mul,mul_comm])
  have hl (a b : A) (hb : b ∈ V) : a*b - φ a • b ∈ K := by
    have ha : a - φ a • (1:A) ∈ RingHom.ker φ := by rw [RingHom.mem_ker]; simp
    rw [← one_mul b, ← smul_mul_assoc, one_mul, ← sub_mul]
    exact Submodule.mem_sup_right (show (a - φ a • (1:A))*b ∈ J from
      Ideal.mul_mem_mul ha (hvi hb))
  have hr (a b : A) (hb : b ∈ V) : b*a - ψ a • b ∈ K := by
    have ha : op a - ψ a • (1:Aᵐᵒᵖ) ∈ RingHom.ker χ := by
      rw [RingHom.mem_ker,map_sub,map_smul,map_one,smul_eq_mul,mul_one]; exact sub_self _
    change e.toLinearMap (b*a - ψ a • b) ∈ U
    rw [map_sub,map_smul]
    change op (b*a) - ψ a • op b ∈ U
    rw [op_mul, ← one_mul (op b), ← smul_mul_assoc,one_mul,← sub_mul]
    exact Submodule.mem_sup_left (Ideal.mul_mem_mul ha (show op b ∈ oppIdeal I from hvi hb))
  have hv := hspan K (kill_mod hop φ ψ V K hc hl hr)
  apply hχ.not_ge
  change oppIdeal I ≤ U
  rw [hi]
  apply Ideal.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact hv hx

end Small

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
variable [NormOneClass A] [CompleteSpace A]

/-- Corollary 6.3. A finite-dimensional commutator span forces commutativity. -/
theorem commutes_of_finite_commutator_span (hop : OpenMul A)
    (hV : FiniteDimensional ℂ (Submodule.span ℂ {z : A | ∃ a b : A, z = a*b-b*a})) :
    Commutes A := by
  let V := Submodule.span ℂ {z : A | ∃ a b : A, z = a*b-b*a}
  have hc (a b : A) : a*b-b*a ∈ V := Submodule.subset_span ⟨a,b,rfl⟩
  have he := Small.kill_ideal hop V hc (fun K hK => Submodule.span_le.mpr (by
    rintro _ ⟨a,b,rfl⟩
    exact hK a b))
  intro a b
  have hz : a*b-b*a ∈ Ideal.span (V : Set A) := Ideal.subset_span (hc a b)
  rwa [he,Ideal.mem_bot,sub_eq_zero] at hz

/-- In particular, this holds for a finite-dimensional Jacobson radical. -/
theorem commutes_of_finite_radical (hop : OpenMul A)
    (hJ : FiniteDimensional ℂ (Ring.jacobson A)) : Commutes A := by
  let V := Submodule.span ℂ {z : A | ∃ a b : A, z = a*b-b*a}
  let J := (Ring.jacobson A).restrictScalars ℂ
  have h : V ≤ J := Submodule.span_le.mpr (by
    rintro _ ⟨a,b,rfl⟩
    exact commutator_mem_jacobson hop a b)
  have : FiniteDimensional ℂ J := hJ
  exact commutes_of_finite_commutator_span hop (FiniteDimensional.of_injective
    (Submodule.inclusion h) (Submodule.inclusion_injective h))

end OpenMultiplication
