module

public import OpenMultiplication.Defs
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Sharp factorisation at zero

We use a contractive approximate unit instead of representing the algebra on a Hilbert
space. Starting at the formal product d · 1, each step multiplies the second factor on
the left by (2 + e)/3, for a suitable approximate unit e, and compensates on the right
of the first factor. The scalar part of the second factor tends geometrically to zero.
-/

namespace OpenMultiplication
open Filter Topology

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Divide on the right by the formal element (2 + e)/3, keeping the solution close to x.
We obtain the solution by iterating a contraction of ratio 1/2 inside the algebra. -/
private theorem divide_step (x e : A) (he : ‖e‖ ≤ 1) :
    ∃ u : A, (2/3 : ℝ) • u + (1/3 : ℝ) • (u * e) = x ∧ dist x u ≤ ‖x - x * e‖ := by
  let F : A → A := fun u => x + (1/2 : ℝ) • (x - u * e)
  have hc (u v : A) : dist (F u) (F v) ≤ (1/2 : ℝ) * dist u v := by
    simp only [F, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_left,
      ← sub_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 1 / 2 by norm_num)]
    rw [norm_sub_rev u v]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) he)) (by norm_num)
  let a : ℕ → A := fun n => F^[n] x
  have hs (n : ℕ) : a (n+1) = F (a n) := Function.iterate_succ_apply' F n x
  have ha (n : ℕ) : dist (a n) (a (n+1)) ≤ (1/2 * ‖x - x * e‖) * (1/2 : ℝ)^n := by
    induction n with
    | zero =>
      rw [hs, dist_comm]
      change dist (x + (1/2 : ℝ) • (x - x * e)) x ≤ _
      simp [dist_eq_norm, norm_smul]
    | succ n ih =>
      rw [hs (n+1), hs n]
      rw [hs n] at ih
      refine (hc _ _).trans ?_
      calc
        _ ≤ (1/2 : ℝ) * ((1/2 * ‖x - x * e‖) * (1/2 : ℝ)^n) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num) ha)
  have hF : Continuous F := by unfold F; fun_prop
  have heq : F u = u := by
    apply tendsto_nhds_unique (hF.continuousAt.tendsto.comp hu)
    have h := (tendsto_add_atTop_iff_nat 1).2 hu
    simpa only [Function.comp_def, hs] using h
  refine ⟨u, ?_, ?_⟩
  · have hh : u = x + (1/2 : ℝ) • (x - u * e) := heq.symm
    conv_lhs => lhs; rhs; rw [hh]
    module
  · have h := dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) ha hu
    change dist (a 0) u ≤ _
    exact h.trans (by norm_num)

/-- In the unitisation, replace the pair (x,b+t) by (u,v+2t/3).
Their products agree, with independent control of the two increments. -/
private theorem factor_step (x b : A) (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ p : A × A, ((2/3 : ℝ) * t) • p.1 + p.1 * p.2 = t • x + x * b ∧
      dist x p.1 ≤ ε * t ∧ dist b p.2 ≤ (2/3 : ℝ) * t ∧
      (‖b‖ ≤ 1 - t → ‖p.2‖ ≤ 1 - (2/3 : ℝ) * t) := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have h := CStarAlgebra.increasingApproximateUnit A
  obtain ⟨e, he, hx, hb⟩ := (h.eventually_norm.and
    ((Metric.tendsto_nhds.mp (h.tendsto_mul_left x) _ (mul_pos hε ht)).and
     (Metric.tendsto_nhds.mp (h.tendsto_mul_right b) _ ht))).exists
  obtain ⟨u, hu, hdist⟩ := divide_step x e he
  let v := (2/3 : ℝ) • b + (1/3 : ℝ) • (e * b + t • e)
  refine ⟨(u, v), ?_, ?_, ?_, ?_⟩
  · change ((2/3 : ℝ) * t) • u + u * v = t • x + x * b
    rw [← hu]
    simp only [v, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  · rw [dist_eq_norm, norm_sub_rev] at hx
    exact hdist.trans hx.le
  · rw [dist_eq_norm] at hb
    change dist b v ≤ _
    rw [dist_comm, dist_eq_norm]
    have hv : v - b = (1/3 : ℝ) • (e * b - b + t • e) := by unfold v; module
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 1 / 3 by norm_num)]
    have hi := norm_add_le (e * b - b) (t • e)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hi
    linarith [mul_le_of_le_one_right ht.le he]
  · intro hb'
    change ‖v‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (show (0:ℝ) < 1 / 3 by norm_num), abs_of_pos (show (0:ℝ) < 2 / 3 by norm_num)]
    have hi := norm_add_le (e * b) (t • e)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hi
    linarith [mul_le_of_le_one_right ht.le he, norm_mul_le e b,
      mul_le_of_le_one_left (norm_nonneg b) he]

/-- The factorisation theorem with one factor of norm at most one. -/
theorem cstar_factor_contract (d : A) (R : ℝ) (hd : ‖d‖ < R) :
    ∃ x y : A, ‖x‖ < R ∧ ‖y‖ ≤ 1 ∧ x * y = d := by
  let ε := (R - ‖d‖) / 4
  have hε : 0 < ε := by unfold ε; linarith
  let q : ℝ := 2/3
  have hq : 0 < q := by unfold q; norm_num
  have hq' : q < 1 := by unfold q; norm_num
  choose g hg using fun (n : ℕ) (p : A × A) =>
    factor_step p.1 p.2 (q ^ n) ε (pow_pos hq n) hε
  let a : ℕ → A × A := Nat.rec (motive := fun _ => A × A) (d, 0) g
  let u (n : ℕ) := (a n).1
  let v (n : ℕ) := (a n).2
  have hx (n : ℕ) : dist (u n) (u (n+1)) ≤ ε * q ^ n := (hg n (a n)).2.1
  have hy (n : ℕ) : dist (v n) (v (n+1)) ≤ q * q ^ n := (hg n (a n)).2.2.1
  have hb (n : ℕ) : ‖v n‖ ≤ 1 - q ^ n := by
    induction n with
    | zero => change ‖(0:A)‖ ≤ _; simp
    | succ n ih =>
      rw [pow_succ']
      exact (hg n (a n)).2.2.2 ih
  have hprod (n : ℕ) : (q ^ n) • u n + u n * v n = d := by
    induction n with
    | zero => change (q ^ 0) • d + d * 0 = d; simp
    | succ n ih =>
      rw [pow_succ']
      exact (hg n (a n)).1.trans ih
  obtain ⟨x, hxu⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq' hx)
  obtain ⟨y, hyv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq' hy)
  refine ⟨x, y, ?_, ?_, ?_⟩
  · have hh : dist d x ≤ ε / (1 - q) :=
      dist_le_of_le_geometric_of_tendsto₀ _ _ hq' hx hxu
    rw [dist_comm, dist_eq_norm] at hh
    have hh' : ε / (1 - q) = 3 * ε := by unfold q; norm_num; ring
    rw [hh'] at hh
    unfold ε at hh
    linarith [norm_le_norm_sub_add x d]
  · exact le_of_tendsto hyv.norm <| .of_forall fun n =>
      (hb n).trans (sub_le_self _ (pow_nonneg hq.le n))
  · have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').smul hxu).add (hxu.mul hyv)
    simp only [zero_smul, zero_add] at he
    apply tendsto_nhds_unique he
    simp only [hprod]
    exact tendsto_const_nhds

/-- Sharp factorisation at zero for any (possibly non-unital) C⋆-algebra. -/
theorem cstar_factor (d : A) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hd : ‖d‖ < r * s) :
    ∃ x y : A, ‖x‖ < r ∧ ‖y‖ < s ∧ x * y = d := by
  have hdiv : ‖d‖ / r < s := (div_lt_iff₀ hr).mpr (by rwa [mul_comm s r])
  obtain ⟨t, hmax, hts⟩ := exists_between (max_lt hdiv hs)
  obtain ⟨hlt, ht⟩ := max_lt_iff.mp hmax
  obtain ⟨x, y, hx, hy, he⟩ := cstar_factor_contract d (r * t) (by
    rw [mul_comm r t]
    exact (div_lt_iff₀ hr).mp hlt)
  refine ⟨t⁻¹ • x, t • y, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
    exact (div_lt_iff₀ ht).mpr hx
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le hy).trans_lt hts
  · rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ ht.ne', he]

end OpenMultiplication
