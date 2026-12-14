module

public import OpenMultiplication.Rows
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Reindexing rows in a non-unital C⋆-algebra
The C⋆-identity makes shifts isometric on finite sums. We extend each
shift by taking limits, without passing to a multiplier algebra.
-/

open Filter Topology
namespace OpenMultiplication.Rows

variable {A ι D : Type*} [NonUnitalCStarAlgebra A] (R : Rows A ι D)

def total (f : ι → ι) (L : List (ι × D)) : A :=
  (L.map fun t => R.gen (f t.1) t.2).sum

theorem inner_total {f : ι → ι} (hf : Function.Injective f) (L M : List (ι × D)) :
    star (R.total f L) * R.total f M = star (R.total id L) * R.total id M := by
  induction L with
  | nil => simp [total]
  | cons p L ih =>
    have step : star (R.gen (f p.1) p.2) * R.total f M =
        star (R.gen p.1 p.2) * R.total id M := by
      clear ih
      induction M with
      | nil => simp [total]
      | cons q M h =>
        have hcell : star (R.gen (f p.1) p.2) * R.gen (f q.1) q.2 =
            star (R.gen p.1 p.2) * R.gen q.1 q.2 := by
          by_cases h : p.1 = q.1
          · rw [h]; exact R.same _ _ _ _
          · rw [R.orth _ _ (hf.ne h), R.orth _ _ h]
        simp only [total, List.map_cons, List.sum_cons, mul_add, id_eq] at h ⊢
        rw [hcell, h]
    simp only [total, List.map_cons, List.sum_cons, star_add, add_mul, id_eq] at ih step ⊢
    rw [step, ih]

theorem orth_total {f g : ι → ι} (hfg : ∀ i j, f i ≠ g j) (L M : List (ι × D)) :
    star (R.total f L) * R.total g M = 0 := by
  induction L with
  | nil => simp [total]
  | cons p L ih =>
    have step : star (R.gen (f p.1) p.2) * R.total g M = 0 := by
      clear ih
      induction M with
      | nil => simp [total]
      | cons q M h =>
        simp only [total, List.map_cons, List.sum_cons, mul_add] at h ⊢
        rw [R.orth _ _ (hfg _ _), h, add_zero]
    simp only [total, List.map_cons, List.sum_cons, star_add, add_mul] at ih step ⊢
    rw [step, ih, add_zero]

private theorem norm_from_inner {a b : A} (h : star a * a = star b * b) : ‖a‖ = ‖b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, sq, ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self, h]

theorem dist_total {f : ι → ι} (hf : Function.Injective f) (L M : List (ι × D)) :
    dist (R.total f L) (R.total f M) = dist (R.total id L) (R.total id M) := by
  rw [dist_eq_norm, dist_eq_norm]
  apply norm_from_inner
  simp only [star_sub, sub_mul, mul_sub, R.inner_total hf]

/-- The graph of reindexing by f, completed in both coordinates. -/
def Shift (f : ι → ι) (a b : A) : Prop :=
  ∃ L : ℕ → List (ι × D), Tendsto (fun n => R.total id (L n)) atTop (𝓝 a) ∧
    Tendsto (fun n => R.total f (L n)) atTop (𝓝 b)

theorem shift_exists {f : ι → ι} (hf : Function.Injective f) (a : A) :
    ∃ b, R.Shift f a b := by
  have hd : DenseRange (R.total id) := R.dense
  obtain ⟨u, hu, ha⟩ := mem_closure_iff_seq_limit.mp (hd a)
  choose L hL using hu
  have h : Tendsto (fun n => R.total id (L n)) atTop (𝓝 a) := by
    simpa only [hL] using ha
  have hc : CauchySeq (fun n => R.total f (L n)) := by
    rw [Metric.cauchySeq_iff]
    simpa only [R.dist_total hf] using (Metric.cauchySeq_iff.mp h.cauchySeq)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨b, L, h, hb⟩

variable {R} {a b a' b' : A} {f g : ι → ι}

theorem Shift.inner (ha : R.Shift f a a') (hb : R.Shift f b b') (hf : Function.Injective f) :
    star a' * b' = star a * b := by
  obtain ⟨L, hl, hl'⟩ := ha
  obtain ⟨M, hm, hm'⟩ := hb
  exact tendsto_nhds_unique_of_eventuallyEq (hl'.star.mul hm') (hl.star.mul hm)
    (.of_forall fun n => R.inner_total hf (L n) (M n))

theorem Shift.orthogonal (ha : R.Shift f a a') (hb : R.Shift g b b')
    (hfg : ∀ i j, f i ≠ g j) : star a' * b' = 0 := by
  obtain ⟨L, _, hl'⟩ := ha
  obtain ⟨M, _, hm'⟩ := hb
  exact tendsto_nhds_unique_of_eventuallyEq (hl'.star.mul hm') tendsto_const_nhds
    (.of_forall fun n => R.orth_total hfg (L n) (M n))

theorem Shift.norm_eq (ha : R.Shift f a a') (hf : Function.Injective f) :
    ‖a'‖ = ‖a‖ := norm_from_inner (ha.inner ha hf)

theorem Shift.dist_eq (ha : R.Shift f a a') (hb : R.Shift f b b')
    (hf : Function.Injective f) : dist a' b' = dist a b := by
  obtain ⟨L, hl, hl'⟩ := ha
  obtain ⟨M, hm, hm'⟩ := hb
  exact tendsto_nhds_unique_of_eventuallyEq (hl'.dist hm') (hl.dist hm)
    (.of_forall fun n => R.dist_total hf (L n) (M n))

/-- The finite set can be chosen before the injection. -/
theorem finite_control (R : Rows A ι D) (a : A) (ε : ℝ) (he : 0 < ε) :
    ∃ S : Finset ι, ∀ f : ι → ι, Function.Injective f → (∀ i ∈ S, f i = i) →
      ∀ a' : A, R.Shift f a a' → ‖a' - a‖ < ε := by
  classical
  have hd : DenseRange (R.total id) := R.dense
  obtain ⟨L, hL⟩ := Metric.denseRange_iff.mp hd a (ε/2) (half_pos he)
  refine ⟨(L.map Prod.fst).toFinset, ?_⟩
  intro f hf hfix a' ha
  have h0 : R.total f L = R.total id L := by
    unfold total
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [hfix t.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))]
    rfl
  have h1 : R.Shift f (R.total id L) (R.total id L) := by
    refine ⟨fun _ => L, tendsto_const_nhds, ?_⟩
    simp only [h0]
    exact tendsto_const_nhds
  rw [← dist_eq_norm]
  apply (dist_triangle a' (R.total id L) a).trans_lt
  rw [ha.dist_eq h1 hf, dist_comm (R.total id L) a]
  linarith

end OpenMultiplication.Rows
