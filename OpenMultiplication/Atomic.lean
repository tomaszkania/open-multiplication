module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Transfer of convolution to the group ultrapower

A uniformly summable family has well-defined limit coefficients at all germs.
Their mass is bounded by the same constant. To transfer convolution, retain
a finite set of large coefficients in the first factor. Outside the chosen
representatives the first factor is uniformly small along the ultrafilter.
The bound for the second factor then controls the two convolution tails.
-/

open Filter Topology

namespace OpenMultiplication

variable {G : Type*}

/-- A common bound for the total absolute mass at each coordinate. -/
def L1Bound (f : ℕ → G → ℂ) (M : ℝ) : Prop :=
  ∀ n, Summable (fun y => ‖f n y‖) ∧ ∑' y, ‖f n y‖ ≤ M

variable (U : Ultrafilter ℕ) (f g : ℕ → G → ℂ)

/-- Pick representatives only for finite-sum comparisons and to define the limit.
The theorem `atom_tendsto` works with every representative. -/
noncomputable def rep (y : Germ U.toFilter G) : ℕ → G :=
  Quotient.out (s := germSetoid U.toFilter G) y

private theorem rep_eq (y : Germ U.toFilter G) : (rep U y : Germ U.toFilter G) = y :=
  Quotient.out_eq (s := germSetoid U.toFilter G) y

/-- Limit coefficients on the ultrapower. -/
noncomputable def atom (y : Germ U.toFilter G) : ℂ :=
  limUnder U.toFilter fun n => f n (rep U y n)

private theorem atom_rep {M : ℝ} (hf : L1Bound f M) (y : Germ U.toFilter G) :
    Tendsto (fun n => f n (rep U y n)) U.toFilter (𝓝 (atom U f y)) := by
  apply tendsto_nhds_limUnder
  let a := fun n => f n (rep U y n)
  have he : ∀ᶠ n in U.toFilter, a n ∈ Metric.closedBall (0 : ℂ) M := by
    refine .of_forall fun n => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((hf n).1.le_tsum (rep U y n) (fun _ _ => norm_nonneg _)).trans (hf n).2
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds
    (Ultrafilter.map a U) (le_principal_iff.mpr he)
  rw [Ultrafilter.coe_map] at hz
  exact ⟨z, hz⟩

/-- The limit formula for any representative of a germ. -/
theorem atom_tendsto {M : ℝ} (hf : L1Bound f M) (x : ℕ → G) :
    Tendsto (fun n => f n (x n)) U.toFilter (𝓝 (atom U f x)) := by
  apply (atom_rep U f hf x).congr'
  filter_upwards [Germ.coe_eq.mp (rep_eq U (x : Germ U.toFilter G))] with n hn
  exact congrArg (f n) hn

/-- Distinct members of a finite set have simultaneously distinct representatives
on an ultrafilter-large set of coordinates. -/
private theorem rep_inj (S : Finset (Germ U.toFilter G)) :
    ∀ᶠ n in U.toFilter, Set.InjOn (fun y => rep U y n) (S : Set (Germ U.toFilter G)) := by
  have he : ∀ᶠ n in U.toFilter, ∀ y ∈ S, ∀ z ∈ S, rep U y n = rep U z n → y = z := by
    refine (eventually_all_finset S).mpr fun y _ => (eventually_all_finset S).mpr fun z _ => ?_
    by_cases h : y = z
    · exact .of_forall fun _ _ => h
    · have hne : ¬ (rep U y =ᶠ[U.toFilter] rep U z) := by
        intro hrep
        exact h ((rep_eq U y).symm.trans ((Germ.coe_eq.mpr hrep).trans (rep_eq U z)))
      exact (Ultrafilter.eventually_not.mpr hne).mono fun _ hn hh => (hn hh).elim
  exact he.mono fun _ hh _ hy _ hz => hh _ hy _ hz

/-- Total mass cannot increase under passage to limit coefficients. -/
theorem atom_bound {M : ℝ} (hf : L1Bound f M) :
    Summable (fun y => ‖atom U f y‖) ∧ ∑' y, ‖atom U f y‖ ≤ M := by
  classical
  have hb (S : Finset (Germ U.toFilter G)) : ∑ y ∈ S, ‖atom U f y‖ ≤ M := by
    apply le_of_tendsto (tendsto_finsetSum (f := fun y n => ‖f n (rep U y n)‖) S
      fun y _ => (atom_rep U f hf y).norm)
    filter_upwards [rep_inj U S] with n hn
    let T := S.image (fun y => rep U y n)
    have hsum := ((hf n).1.sum_le_tsum T (fun _ _ => norm_nonneg _)).trans (hf n).2
    rwa [show T = S.image (fun y => rep U y n) from rfl, Finset.sum_image hn] at hsum
  have hs : Summable (fun y => ‖atom U f y‖) := summable_of_sum_le (fun _ => norm_nonneg _) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-- Transfer a difference of two bounded families. -/
theorem atom_sub {M N : ℝ} (hf : L1Bound f M) (hg : L1Bound g N) :
    atom U (fun n y => f n y - g n y) = fun y => atom U f y - atom U g y := by
  funext y
  exact ((atom_rep U f hf y).sub (atom_rep U g hg y)).limUnder_eq

/-- In particular, a common bound for the distance between two families is preserved. -/
theorem atom_dist {M N R : ℝ} (hf : L1Bound f M) (hg : L1Bound g N)
    (hd : L1Bound (fun n y => f n y - g n y) R) :
    ∑' y, ‖atom U f y - atom U g y‖ ≤ R := by
  have h := (atom_bound U _ hd).2
  rwa [atom_sub U f g hf hg] at h

/-- A moving point mass becomes the point mass at its germ. -/
theorem atom_delta [DecidableEq G] [DecidableEq (Germ U.toFilter G)] (w : ℕ → G) (c : ℂ) :
    atom U (fun n g => if g = w n then c else 0) =
      fun g => if g = (w : Germ U.toFilter G) then c else 0 := by
  funext y
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  by_cases h : y = (w : Germ U.toFilter G)
  · filter_upwards [Germ.coe_eq.mp ((rep_eq U y).trans h)] with n hn
    rw [ite_eq_left h, ite_eq_left hn]
  · have hne : ¬ (rep U y =ᶠ[U.toFilter] w) := fun he =>
      h ((rep_eq U y).symm.trans (Germ.coe_eq.mpr he))
    filter_upwards [Ultrafilter.eventually_not.mpr hne] with n hn
    simp [h, hn]

/-- The uniform tail bound. A hypothetical sequence of exceptional points
would represent a new large coefficient outside the prescribed finite set. -/
private theorem outside_rep [Nonempty G] {M : ℝ} (hf : L1Bound f M)
    (S : Finset (Germ U.toFilter G)) (t : ℝ) (hS : ∀ y ∉ S, ‖atom U f y‖ < t) :
    ∀ᶠ n in U.toFilter, ∀ z, (∀ y ∈ S, z ≠ rep U y n) → ‖f n z‖ < t := by
  classical
  by_contra hn
  let P (n : ℕ) (z : G) := (∀ y ∈ S, z ≠ rep U y n) ∧ t ≤ ‖f n z‖
  have hex : ∀ᶠ n in U.toFilter, ∃ z, P n z := by
    refine (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)).mono fun n hn' => ?_
    by_contra hh
    exact hn' fun z hz => lt_of_not_ge fun hge => hh ⟨z, hz, hge⟩
  have hc (n : ℕ) : ∃ z, (∃ z, P n z) → P n z := by
    by_cases h : ∃ z, P n z
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary G, fun ha => (h ha).elim⟩
  choose z hz using hc
  have he : ∀ᶠ n in U.toFilter, P n (z n) := hex.mono hz
  have hnot : (z : Germ U.toFilter G) ∉ S := by
    intro hzS
    obtain ⟨n, hn₁, hn₂⟩ :=
      (he.and (Germ.coe_eq.mp (rep_eq U (z : Germ U.toFilter G)))).exists
    exact hn₁.1 _ hzS hn₂.symm
  exact (hS z hnot).not_ge (ge_of_tendsto (atom_tendsto U f hf z).norm
    (he.mono fun _ h => h.2))

variable [Group G]

/-- Summability of the convolution at a point follows by comparison with the
translated absolute mass of the second factor. -/
private theorem conv_sum (a b : G → ℂ) (ha : Summable (fun y => ‖a y‖))
    (hb : Summable (fun y => ‖b y‖)) (x : G) :
    Summable (fun y => a y * b (y⁻¹ * x)) := by
  let e := (Equiv.inv G).trans (Equiv.mulRight x)
  apply Summable.of_norm_bounded
    ((hb.comp_injective e.injective).mul_left (∑' y, ‖a y‖))
  intro y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ha.le_tsum y (fun _ _ => norm_nonneg _)) (norm_nonneg _)

/-- Estimate the error from discarding all terms outside a finite set. -/
private theorem conv_tail (a b : G → ℂ) (ha : Summable (fun y => ‖a y‖))
    (hb : Summable (fun y => ‖b y‖)) (x : G) (N : ℝ) (hN : ∑' y, ‖b y‖ ≤ N)
    (S : Finset G) (t : ℝ) (ht : 0 < t) (hS : ∀ y ∉ S, ‖a y‖ < t) :
    dist (∑' y, a y * b (y⁻¹*x)) (∑ y ∈ S, a y * b (y⁻¹*x)) ≤ t * N := by
  classical
  let e := (Equiv.inv G).trans (Equiv.mulRight x)
  let c (y : G) := a y * b (y⁻¹*x)
  have hc : Tendsto (fun J : Finset G => ∑ y ∈ J, c y) atTop (𝓝 (∑' y, c y)) :=
    (conv_sum a b ha hb x).hasSum
  apply le_of_tendsto (hc.dist (tendsto_const_nhds (x := ∑ y ∈ S, c y)))
  filter_upwards [eventually_ge_atTop S] with J hJ
  rw [dist_eq_norm, ← Finset.sum_sdiff_eq_sub hJ]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ y ∈ J \ S, t * ‖b (e y)‖ := by
      apply Finset.sum_le_sum
      intro y hy
      rw [show c y = a y * b (e y) from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right (hS y (Finset.mem_sdiff.mp hy).2).le (norm_nonneg _)
    _ ≤ t * N := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ ht.le
      have h := (hb.sum_le_tsum ((J \ S).image e) (fun _ _ => norm_nonneg _)).trans hN
      rwa [Finset.sum_image e.injective.injOn] at h

/-- The coefficient of the convolution at a moving point converges to the
convolution of the limit coefficients at the corresponding germ. -/
theorem atom_convolution {M N : ℝ} (hf : L1Bound f M) (hg : L1Bound g N) (x : ℕ → G) :
    Tendsto (fun n => ∑' y, f n y * g n (y⁻¹ * x n)) U.toFilter
      (𝓝 (∑' y, atom U f y * atom U g (y⁻¹ * (x : Germ U.toFilter G)))) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t, ht, htN⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) N
  rw [mul_comm] at htN
  obtain ⟨hF, _⟩ := atom_bound U f hf
  obtain ⟨hG, hGN⟩ := atom_bound U g hg
  have he : {y | ‖atom U f y‖ < t} ∈ cofinite :=
    hF.tendsto_cofinite_zero.eventually_lt_const ht
  let S := (mem_cofinite.mp he).toFinset
  have hS (y : Germ U.toFilter G) (hy : y ∉ S) : ‖atom U f y‖ < t := by
    by_contra hn
    exact hy ((mem_cofinite.mp he).mem_toFinset.mpr hn)
  have htail := conv_tail (atom U f) (atom U g) hF hG (x : Germ U.toFilter G) N hGN S t ht hS
  have hsum : Tendsto (fun n => ∑ y ∈ S, f n (rep U y n) * g n ((rep U y n)⁻¹ * x n))
      U.toFilter (𝓝 (∑ y ∈ S, atom U f y * atom U g (y⁻¹ * (x : Germ U.toFilter G)))) := by
    apply tendsto_finsetSum
    intro y _
    have hy := atom_tendsto U g hg ((rep U y)⁻¹ * x)
    rw [Germ.coe_mul, Germ.coe_inv, rep_eq] at hy
    exact (atom_rep U f hf y).mul hy
  filter_upwards [rep_inj U S, outside_rep U f hf S t hS,
    Metric.tendsto_nhds.mp hsum (ε/3) (by positivity)] with n hinj hsmall hmid
  have htail' := conv_tail (f n) (g n) (hf n).1 (hg n).1 (x n) N (hg n).2
    (S.image (fun y => rep U y n)) t ht
    (fun z hz => hsmall z fun y hy heq => hz (Finset.mem_image.mpr ⟨y, hy, heq.symm⟩))
  rw [Finset.sum_image hinj] at htail'
  rw [dist_comm] at htail
  exact lt_of_le_of_lt (dist_triangle4 _ _ _ _)
    (lt_of_le_of_lt (add_le_add (add_le_add htail' hmid.le) htail)
      (by linarith only [htN]))

end OpenMultiplication
