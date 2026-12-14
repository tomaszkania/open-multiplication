module

public import OpenMultiplication.Radical

@[expose] public section

/-!
# Commutators in the closed powers of the Jacobson radical

We work modulo closed ideals throughout. Openness is used in the original
algebra, by perturbing a radical product by a small scalar. This avoids
having to transfer openness to every quotient separately.
-/

namespace OpenMultiplication

universe u

/-- A continuous bilinear map vanishing on pairs with zero product
factors through multiplication. -/
def ZeroProductDetermined (B : Type u) [Ring B] [Algebra ℂ B] [TopologicalSpace B] : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : B →ₗ[ℂ] B →ₗ[ℂ] X), Continuous (fun p : B × B => T p.1 p.2) →
    (∀ x y, x * y = 0 → T x y = 0) → ∀ x y, T x y = T 1 (x * y)

/-- Continuous surjective algebra homomorphisms preserve the property.
This also gives invariance under isomorphisms of Banach algebras. -/
theorem ZeroProductDetermined.of_surjective
    {B C : Type u} [Ring B] [Algebra ℂ B] [TopologicalSpace B]
    [Ring C] [Algebra ℂ C] [TopologicalSpace C] (hB : ZeroProductDetermined B)
    (q : B →ₐ[ℂ] C) (hq : Continuous q) (hs : Function.Surjective q) :
    ZeroProductDetermined C := by
  intro X _ _ _ T hT hz x y
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  have he := hB X (T.compl₁₂ q.toLinearMap q.toLinearMap)
    (hT.comp (hq.prodMap hq))
    (fun a b hab => hz (q a) (q b) (by rw [← map_mul, hab, map_zero])) x y
  simpa only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, map_one, map_mul] using he

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- A bilinear map with values modulo a closed ideal descends to the quotient
in both variables when it vanishes on products in the defining ideal. -/
theorem ZeroProductDetermined.mod_ideal {I K : Ideal A} [I.IsTwoSided] [IsClosed (K : Set A)]
    (hZ : ZeroProductDetermined (A ⧸ I)) (T : A →ₗ[ℂ] A →ₗ[ℂ] A)
    (hT : Continuous (fun p : A × A => T p.1 p.2))
    (hz : ∀ x y, x * y ∈ I → T x y ∈ K) (x y : A) : T x y - T 1 (x * y) ∈ K := by
  let q := Ideal.Quotient.mkₐ ℂ I
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective ℂ I
  choose s hs using Ideal.Quotient.mkₐ_surjective ℂ I
  let Q : (A ⧸ I) → (A ⧸ I) → A ⧸ K :=
    fun a b => Submodule.Quotient.mk (T (s a) (s b))
  have hQ (a b : A) : Q (q a) (q b) = Submodule.Quotient.mk (T a b) := by
    have ha : s (q a) - a ∈ I := Ideal.Quotient.eq.mp (hs (q a))
    have hb : s (q b) - b ∈ I := Ideal.Quotient.eq.mp (hs (q b))
    apply (Submodule.Quotient.eq K).mpr
    have h₁ := hz _ _ (I.mul_mem_right (s (q b)) ha)
    have h₂ := hz _ _ (I.mul_mem_left a hb)
    rw [map_sub, LinearMap.sub_apply] at h₁
    rw [map_sub] at h₂
    simpa only [sub_add_sub_cancel] using K.add_mem h₁ h₂
  let U : (A ⧸ I) →ₗ[ℂ] (A ⧸ I) →ₗ[ℂ] A ⧸ K := LinearMap.mk₂ ℂ Q
    (by
      intro a b c
      obtain ⟨a, rfl⟩ := hq a
      obtain ⟨b, rfl⟩ := hq b
      obtain ⟨c, rfl⟩ := hq c
      rw [← map_add, hQ, hQ, hQ, map_add, LinearMap.add_apply, Submodule.Quotient.mk_add])
    (by
      intro z a b
      obtain ⟨a, rfl⟩ := hq a
      obtain ⟨b, rfl⟩ := hq b
      rw [← map_smul, hQ, hQ, map_smul, LinearMap.smul_apply, Submodule.Quotient.mk_smul])
    (by
      intro a b c
      obtain ⟨a, rfl⟩ := hq a
      obtain ⟨b, rfl⟩ := hq b
      obtain ⟨c, rfl⟩ := hq c
      rw [← map_add, hQ, hQ, hQ, map_add, Submodule.Quotient.mk_add])
    (by
      intro z a b
      obtain ⟨a, rfl⟩ := hq a
      obtain ⟨b, rfl⟩ := hq b
      rw [← map_smul, hQ, hQ, map_smul, Submodule.Quotient.mk_smul])
  have hu : Continuous (fun p : (A ⧸ I) × (A ⧸ I) => U p.1 p.2) := by
    have ho : IsOpenQuotientMap q := I.isOpenQuotientMap_mkQ
    apply (ho.prodMap ho).isQuotientMap.continuous_iff.mpr
    exact (K.continuous_mkQ.comp hT).congr fun p => (hQ p.1 p.2).symm
  have hu₀ : ∀ a b, a * b = 0 → U a b = 0 := by
    intro a b
    obtain ⟨a, rfl⟩ := hq a
    obtain ⟨b, rfl⟩ := hq b
    rw [← map_mul]
    intro hab
    exact (hQ a b).trans ((Submodule.Quotient.mk_eq_zero K).mpr
      (hz a b (Ideal.Quotient.eq_zero_iff_mem.mp hab)))
  have he : Q (q x) (q y) = Q 1 (q x * q y) := hZ _ U hu hu₀ (q x) (q y)
  rw [← map_one q, ← map_mul, hQ, hQ] at he
  exact (Submodule.Quotient.eq K).mp he

variable [NormOneClass A]

/-- If a radical product is central modulo a closed left ideal, the two
factors commute modulo the same ideal. -/
theorem commutator_mem_of_central_product (hop : OpenMul A) (K : Ideal A)
    (hK : IsClosed (K : Set A)) (x y : A) (hr : x * y ∈ Ring.jacobson A)
    (hc : ∀ a : A, a * (x * y) - x * y * a ∈ K) : x * y - y * x ∈ K := by
  have hf := directlyFinite_of_zero_open (A := A) (fun a b _ => hop a b)
  have hc' : IsClosed {p : A × A | p.1 * p.2 - p.2 * p.1 ∈ K} :=
    hK.preimage ((continuous_fst.mul continuous_snd).sub (continuous_snd.mul continuous_fst))
  apply hc'.closure_subset (a := (x, y))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hop x y ε hε
  obtain ⟨t, ht, htδ⟩ := exists_between hδ
  let c := algebraMap ℂ A (t : ℂ)
  let d := algebraMap ℂ A (t : ℂ)⁻¹
  have hsmall : ‖x * y + c - x * y‖ < δ := by
    rw [add_sub_cancel_left]
    simpa only [c, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using htδ
  obtain ⟨u, v, hu, hv, huv⟩ := h _ hsmall
  refine ⟨(u, v), ?_, ?_⟩
  · have hd : d * c = 1 := by
      unfold d c
      rw [← map_mul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), map_one]
    have hr' : d * (x * y) ∈ Ideal.jacobson (⊥ : Ideal A) := by
      rw [Ideal.jacobson_bot]
      exact Ideal.mul_mem_left _ _ hr
    obtain ⟨w, hw⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson _ hr'
    rw [Ideal.mem_bot, sub_eq_zero] at hw
    have hu₁ : (w * d) * (u * v) = 1 := by
      rw [huv, mul_assoc, mul_add d, hd, hw]
    have hu₂ : u * v * (w * d) = 1 := hf _ _ hu₁
    rw [mul_assoc] at hu₂
    have hu₃ : v * (w * d) * u = 1 := hf _ _ hu₂
    have hcomm : u * (u * v - v * u) ∈ K := by
      rw [mul_sub, ← mul_assoc u v u, huv, mul_add, add_mul, Algebra.commutes,
        add_sub_add_right_eq_sub]
      exact hc u
    have hm := K.mul_mem_left (v * (w * d)) hcomm
    rwa [← mul_assoc, hu₃, one_mul] at hm
  · rw [dist_comm, Prod.dist_eq]
    exact max_lt (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm])

omit [CompleteSpace A] [NormOneClass A] in
private noncomputable def commutatorRight (v : A) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mk₂ ℂ (fun a b => a * (b * v) - b * v * a)
    (by intro a b c; rw [add_mul, mul_add, add_sub_add_comm])
    (by intro z a b; rw [smul_mul_assoc, mul_smul_comm, smul_sub])
    (by intro a b c; rw [add_mul, mul_add, add_mul, add_sub_add_comm])
    (by intro z a b; rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_sub])

/-- Apply the zero product hypothesis to the bilinear map sending
a pair (x, y) to the commutator of x with yv. -/
private theorem commutator_step (hop : OpenMul A)
    (hZ : ZeroProductDetermined (A ⧸ Ring.jacobson A)) (K : Ideal A)
    [hK : IsClosed (K : Set A)] (v : A)
    (hc : ∀ r ∈ Ring.jacobson A, ∀ a : A, a * (r * v) - r * v * a ∈ K) (x y : A) :
    x * (y * v) - y * v * x ∈ K := by
  have ht : Continuous (fun p : A × A => commutatorRight v p.1 p.2) :=
    (continuous_fst.mul (continuous_snd.mul continuous_const)).sub
      ((continuous_snd.mul continuous_const).mul continuous_fst)
  have hz (a b : A) (hab : a * b ∈ Ring.jacobson A) : commutatorRight v a b ∈ K := by
    refine commutator_mem_of_central_product hop K hK a (b * v) ?_ ?_
    · rw [← mul_assoc]
      exact Ideal.mul_mem_right v _ hab
    · rw [← mul_assoc]
      exact hc _ hab
  have he := hZ.mod_ideal (commutatorRight v) ht hz x y
  change x * (y * v) - y * v * x - (1 * (x * y * v) - x * y * v * 1) ∈ K at he
  rwa [one_mul, mul_one, sub_self, sub_zero] at he

omit [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A] in
private theorem central_product_of_radicals {n : ℕ} (hn : 0 < n)
    (ih : ∀ x y : A, x * y - y * x ∈ ((Ring.jacobson A) ^ n).topologicalClosure)
    {r v : A} (hr : r ∈ Ring.jacobson A) (hv : v ∈ Ring.jacobson A) (a : A) :
    a * (r * v) - r * v * a ∈ ((Ring.jacobson A) ^ (n + 1)).topologicalClosure := by
  let R := Ring.jacobson A
  let K := (R ^ (n + 1)).topologicalClosure
  have h₁ : (a * r - r * a) * v ∈ K := by
    have hc : IsClosed {z : A | z * v ∈ K} :=
      (R ^ (n + 1)).isClosed_topologicalClosure.preimage (continuous_id.mul continuous_const)
    refine closure_minimal (s := ((R ^ n : Ideal A) : Set A)) ?_ hc (ih a r)
    intro z hz
    apply (R ^ (n + 1)).le_topologicalClosure
    rw [Submodule.pow_succ]
    exact Ideal.mul_mem_mul hz hv
  have h₂ : r * (a * v - v * a) ∈ K := by
    have hc : IsClosed {z : A | r * z ∈ K} :=
      (R ^ (n + 1)).isClosed_topologicalClosure.preimage (continuous_const.mul continuous_id)
    refine closure_minimal (s := ((R ^ n : Ideal A) : Set A)) ?_ hc (ih a v)
    intro z hz
    apply (R ^ (n + 1)).le_topologicalClosure
    rw [Submodule.pow_succ' R hn.ne']
    exact Ideal.mul_mem_mul hr hz
  have hm := K.add_mem h₁ h₂
  rw [sub_mul, mul_sub, mul_assoc a r v, mul_assoc r a v, ← mul_assoc r v a,
    sub_add_sub_cancel] at hm
  exact hm

/-- Proposition 7.2, one power at a time. Each induction step applies
the zero product hypothesis twice, first to prove centrality of the image
of the radical and then to prove commutativity. -/
theorem commutator_mem_closed_power (hop : OpenMul A)
    (hZ : ZeroProductDetermined (A ⧸ Ring.jacobson A)) (n : ℕ) (hn : 1 ≤ n) (x y : A) :
    x * y - y * x ∈ ((Ring.jacobson A) ^ n).topologicalClosure := by
  induction n, hn using Nat.le_induction generalizing x y with
  | base =>
    rw [Submodule.pow_one]
    exact (Ring.jacobson A).le_topologicalClosure (commutator_mem_jacobson hop x y)
  | succ n hn ih =>
    let K := ((Ring.jacobson A) ^ (n + 1)).topologicalClosure
    have : IsClosed (K : Set A) := Submodule.isClosed_topologicalClosure _
    have hc (v : A) (hv : v ∈ Ring.jacobson A) (a : A) : a * v - v * a ∈ K := by
      have hh := commutator_step hop hZ K v
        (fun _ hr => central_product_of_radicals hn ih hr hv) a 1
      rwa [one_mul] at hh
    have hh := commutator_step hop hZ K 1 (by simpa only [mul_one] using hc) x y
    rwa [mul_one] at hh

/-- Proposition 7.2. All commutators belong to the intersection of the
closed positive powers of the Jacobson radical. -/
theorem proposition_7_2 (hop : OpenMul A)
    (hZ : ZeroProductDetermined (A ⧸ Ring.jacobson A)) (x y : A) :
    x * y - y * x ∈ ⨅ n : ℕ, ((Ring.jacobson A) ^ (n + 1)).topologicalClosure := by
  apply (Submodule.mem_iInf _).mpr
  exact fun n => commutator_mem_closed_power hop hZ (n + 1) (Nat.succ_pos n) x y

theorem commutes_of_residual_bot (hop : OpenMul A)
    (hZ : ZeroProductDetermined (A ⧸ Ring.jacobson A))
    (h0 : (⨅ n : ℕ, ((Ring.jacobson A) ^ (n + 1)).topologicalClosure) = ⊥) :
    Commutes A := by
  intro x y
  have he := proposition_7_2 hop hZ x y
  rwa [h0, Ideal.mem_bot, sub_eq_zero] at he

end OpenMultiplication
