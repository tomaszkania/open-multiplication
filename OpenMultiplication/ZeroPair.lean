module

public import OpenMultiplication.Wiener
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# A zero product in a discrete group algebra

For the cosine element `a = (δ t + δ t⁻¹) / 2` we have `‖1 - a²‖ ≤ 1`.
A polynomial iteration at the boundary of the unit ball gives the positive
square root of `a²` on the circle. Taking its sum and difference with `a`
gives two elements whose product vanishes. The norm estimates below permit
finite reference polynomials to be used in the two-torus obstruction.
-/

open Filter Topology

namespace OpenMultiplication

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

private noncomputable def majorant : ℕ → ℝ
  | 0 => 0
  | n+1 => (1 + majorant n ^ 2) / 2

private noncomputable def iter (x : A) : ℕ → A
  | 0 => 0
  | n+1 => (1/2 : ℂ) • (x + (iter x n) ^ 2)

private theorem iter_norm {x : A} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖iter x n‖ ≤ majorant n := by
  induction n with
  | zero => simp [iter, majorant]
  | succ n ih =>
    rw [iter, majorant, norm_smul, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
    have hn : ‖iter x n ^ 2‖ ≤ ‖iter x n‖ ^ 2 := by rw [pow_two, pow_two]; exact norm_mul_le ..
    have hh := pow_le_pow_left₀ (norm_nonneg _) ih 2
    linarith [norm_add_le x (iter x n ^ 2)]

private theorem iter_diff {x : A} (hx : ‖x‖ ≤ 1) (n m : ℕ) (h : n ≤ m) :
    ‖iter x m - iter x n‖ ≤ majorant m - majorant n := by
  induction n generalizing m with
  | zero => simpa [iter, majorant] using iter_norm hx m
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hd := ih m (Nat.le_of_succ_le_succ h)
      rw [iter, iter, ← smul_sub, add_sub_add_left_eq_sub, norm_smul,
        show ‖(1/2 : ℂ)‖ = 1/2 by norm_num, majorant, majorant]
      let u := iter x m
      let v := iter x n
      have hb : ‖u^2 - v^2‖ ≤ majorant m ^ 2 - majorant n ^ 2 := by
        calc
          _ = ‖u * (u - v) + (u - v) * v‖ := by congr 1; noncomm_ring
          _ ≤ ‖u‖ * ‖u-v‖ + ‖u-v‖ * ‖v‖ :=
            (norm_add_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
          _ ≤ majorant m * (majorant m - majorant n) +
              (majorant m - majorant n) * majorant n := by
            gcongr
            · exact (norm_nonneg _).trans (iter_norm hx m)
            · exact iter_norm hx m
            · exact (norm_nonneg _).trans hd
            · exact iter_norm hx n
          _ = _ := by ring
      dsimp [u,v] at hb
      linarith

private theorem iter_limit [CompleteSpace A] {x : A} (hx : ‖x‖ ≤ 1) :
    ∃ y : A, Tendsto (iter x) atTop (𝓝 y) ∧ ‖y‖ ≤ 1 ∧ (1-y)^2 = 1-x := by
  have hm : Monotone majorant := monotone_nat_of_le_succ fun n => by
    rw [majorant]
    nlinarith [sq_nonneg (majorant n - 1)]
  have hb (n : ℕ) : majorant n ≤ 1 := by
    induction n with
    | zero => simp [majorant]
    | succ n ih =>
      have : 0 ≤ majorant n := (norm_nonneg _).trans (iter_norm hx n)
      rw [majorant]
      nlinarith
  have hc : CauchySeq majorant :=
    (tendsto_atTop_ciSup hm ⟨1, Set.forall_mem_range.mpr hb⟩).cauchySeq
  have hc' : CauchySeq (iter x) := by
    rw [Metric.cauchySeq_iff'] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h := hN n hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hn))] at h
    exact (iter_diff hx N n hn).trans_lt h
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc'
  refine ⟨y, hy, le_of_tendsto hy.norm (.of_forall fun n => (iter_norm hx n).trans (hb n)), ?_⟩
  have ht := ((tendsto_const_nhds (x := x)).add (hy.pow 2)).const_smul (1/2 : ℂ)
  have he : y = (1/2 : ℂ) • (x + y^2) := tendsto_nhds_unique
    (hy.comp (tendsto_add_atTop_nat 1)) (by simpa only [Function.comp_def, iter] using ht)
  have h2 : y + y = x + y^2 := by
    conv_lhs => rw [he]
    module
  calc
    _ = 1 + y^2 - (y + y) := by noncomm_ring
    _ = _ := by rw [h2]; abel

private theorem iter_commute {x a : A} (ha : Commute a x) (n : ℕ) :
    Commute a (iter x n) := by
  induction n with
  | zero => rw [iter]; exact Commute.zero_right _
  | succ n ih =>
    rw [iter]
    exact (ha.add_right (ih.pow_right 2)).smul_right _

private theorem comm_limit {x a y : A} (ha : Commute a x)
    (hy : Tendsto (iter x) atTop (𝓝 y)) : Commute a y := by
  have he : (fun n => a * iter x n) = (fun n => iter x n * a) :=
    funext fun n => (iter_commute ha n).eq
  have h := (tendsto_const_nhds (x := a)).mul hy
  rw [he] at h
  exact tendsto_nhds_unique h (hy.mul tendsto_const_nhds)

private theorem pair_values {z : ℝ} {a b : ℂ} (h : ‖b-1‖ ≤ 1)
    (ha : a = z) (hp : (b+a)*(b-a) = 0) :
    (1/2 : ℂ) * (b+a) = ↑(max z 0) ∧ (1/2 : ℂ) * (b-a) = ↑(max (-z) 0) := by
  subst a
  have hn : 0 ≤ b.re := by
    have hh := (Complex.re_le_norm (1-b)).trans (by rw [norm_sub_rev])
    rw [Complex.sub_re, Complex.one_re] at hh
    linarith
  rcases mul_eq_zero.mp hp with he|he
  · have hb := eq_neg_of_add_eq_zero_left he
    rw [hb, Complex.neg_re, Complex.ofReal_re] at hn
    rw [hb, max_eq_right (neg_nonneg.mp hn), max_eq_left hn]
    push_cast
    constructor <;> ring
  · have hb := sub_eq_zero.mp he
    rw [hb, Complex.ofReal_re] at hn
    rw [hb, max_eq_left hn, max_eq_right (neg_nonpos.mpr hn)]
    push_cast
    constructor <;> ring

/-- A square root for the cosine of an invertible isometry. -/
theorem cosine_root_of_inverse [CompleteSpace A] (u v : A) (he : u * v = 1)
    (hv : v * u = 1) (hu₁ : ‖u‖ = 1) (hv₁ : ‖v‖ = 1) :
    let a := (1/2 : ℂ) • (u + v)
    ∃ b : A, (b+a)*(b-a) = 0 ∧ ‖b-1‖ ≤ 1 := by
  intro a
  let w := (1/2 : ℂ) • (u - v)
  have hc : Commute u v := he.trans hv.symm
  have haw : Commute a w := by
    have hu := (Commute.refl u).sub_right hc
    have hv := hc.symm.sub_right (Commute.refl _)
    exact ((hu.add_left hv).smul_left _).smul_right _
  have hs : a^2 - w^2 = 1 := by
    rw [haw.sq_sub_sq, show a+w = u by dsimp [a,w]; module,
      show a-w = v by dsimp [a,w]; module]
    exact he
  let x := 1 - a^2
  have hx : ‖x‖ ≤ 1 := by
    have hw : ‖w‖ ≤ 1 := by
      dsimp [w]
      rw [norm_smul, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
      linarith [norm_sub_le u v, hu₁, hv₁]
    have hxe : x = -(w^2) := by unfold x; rw [← hs]; abel
    rw [hxe, norm_neg, pow_two]
    exact (norm_mul_le ..).trans (by
      simpa only [one_mul] using mul_le_mul hw hw (norm_nonneg _) zero_le_one)
  obtain ⟨y, hy, hny, hy2⟩ := iter_limit hx
  let b := 1 - y
  have hb : b^2 = a^2 := by rw [show b = 1-y from rfl, hy2]; unfold x; abel
  have hb' : Commute b a :=
    ((Commute.one_right a).sub_right
      (comm_limit ((Commute.one_right a).sub_right ((Commute.refl a).pow_right 2)) hy)).symm
  refine ⟨b, ?_, ?_⟩
  · rw [← hb'.sq_sub_sq, hb, sub_self]
  · rw [show b - 1 = -y by unfold b; abel, norm_neg]
    exact hny

/-- A square root of the squared cosine element in the closed ball about 1. -/
theorem PointMasses.cosine_root {G : Type*} [Group G] [CompleteSpace A]
    (d : PointMasses G A) (t : G) :
    let a := (1/2 : ℂ) • (d.δ t + d.δ t⁻¹)
    ∃ b : A, (b+a)*(b-a) = 0 ∧ ‖b-1‖ ≤ 1 := by
  apply cosine_root_of_inverse _ _ _ _ (d.norm_delta t) (d.norm_delta t⁻¹)
  · rw [← map_mul, mul_inv_cancel, map_one]
  · rw [← map_mul, inv_mul_cancel, map_one]

private theorem scale_zero {u v : A} (h : u * v = 0) :
    ((1/2 : ℂ) • u) * ((1/2 : ℂ) • v) = 0 := by
  rw [smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero]

private theorem eval_pair {a b : A} (hp : (b+a)*(b-a) = 0) (hn : ‖b-1‖ ≤ 1)
    (φ : A →L[ℂ] ℂ) (h1 : φ 1 = 1) (hm : ∀ x y, φ (x*y) = φ x * φ y)
    (hc : ∀ x, ‖φ x‖ ≤ ‖x‖) {z : ℝ} (ha : φ a = (z : ℂ)) :
    φ ((1/2 : ℂ) • (b+a)) = ↑(max z 0) ∧ φ ((1/2 : ℂ) • (b-a)) = ↑(max (-z) 0) := by
  have hb : ‖φ b - 1‖ ≤ 1 := by
    have ht := (hc _).trans hn
    rwa [map_sub, h1] at ht
  have he : φ ((b+a)*(b-a)) = 0 := by rw [hp, map_zero]
  rw [hm, map_add, map_sub] at he
  rw [map_smul, map_smul, map_add, map_sub, smul_eq_mul, smul_eq_mul]
  exact pair_values hb ha he

open GroupL1 in
/-- The positive and negative parts of the cosine, evaluated at every character. -/
theorem cosine_zero_pair {G : Type*} [Group G] (t : G) :
    ∃ u v : GroupL1 G, u * v = 0 ∧ ∀ χ : G →* Circle,
      fourierEval χ u = ↑(max (χ t : ℂ).re 0) ∧
      fourierEval χ v = ↑(max (-(χ t : ℂ).re) 0) := by
  let a := (1/2 : ℂ) • ((masses G).δ t + (masses G).δ t⁻¹)
  obtain ⟨b, hp, hn⟩ := (masses G).cosine_root t
  refine ⟨(1/2 : ℂ) • (b+a), (1/2 : ℂ) • (b-a), scale_zero hp, ?_⟩
  intro χ
  have ho : fourierEval χ 1 = 1 := by
    simpa only [map_one (masses G).δ, map_one χ, Circle.coe_one] using fourierEval_delta χ 1
  have ha : fourierEval χ a = ↑(χ t : ℂ).re := by
    unfold a
    rw [map_smul, smul_eq_mul, map_add, fourierEval_delta, fourierEval_delta, map_inv,
      Circle.coe_inv_eq_conj, Complex.add_conj]
    push_cast
    ring
  exact eval_pair hp hn (fourierEval χ) ho (fourierEval_mul χ) (norm_fourierEval_le χ) ha

/-- The endpoint values used in the winding number obstruction. -/
theorem zero_pair {G : Type*} [Group G] (t : G) :
    ∃ a b : GroupL1 G, a * b = 0 ∧
      (∀ χ : G →* Circle, χ t = 1 → GroupL1.fourierEval χ a = 1) ∧
      (∀ χ : G →* Circle, χ t = -1 → GroupL1.fourierEval χ b = 1) := by
  obtain ⟨u, v, huv, hp⟩ := cosine_zero_pair t
  refine ⟨u, v, huv, ?_, ?_⟩
  · intro χ hχ
    rw [(hp χ).1, hχ, Circle.coe_one]
    norm_num
  · intro χ hχ
    rw [(hp χ).2, hχ, Circle.coe_neg, Circle.coe_one]
    norm_num

end OpenMultiplication
