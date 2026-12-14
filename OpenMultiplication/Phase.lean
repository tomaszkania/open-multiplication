module

public import OpenMultiplication.Classification

@[expose] public section

/-!
# Extension of phases with prescribed moduli

We extend a continuous factorisation on a closed set by adjoining successively the
closed sets where either prescribed modulus is at least 1/(n+1). On each such set
one phase can be extended by the circle extension property, and division gives the
other factor. The resulting limits are locally stationary away from zeros of the
corresponding modulus. At a zero, continuity follows from the prescribed modulus.
-/

namespace OpenMultiplication
open Set Filter Topology

universe u

namespace PhaseExtension

variable {X : Type u} [TopologicalSpace X] {h : X → ℂ} {r s : X → ℝ}

/-- A partial continuous factorisation with prescribed moduli on a closed domain. -/
private structure Patch (h : X → ℂ) (r s : X → ℝ) where
  D : Set X
  closed : IsClosed D
  f : X → ℂ
  g : X → ℂ
  cf : ContinuousOn f D
  cg : ContinuousOn g D
  nf : ∀ x ∈ D, ‖f x‖ = r x
  ng : ∀ x ∈ D, ‖g x‖ = s x
  prod : ∀ x ∈ D, f x * g x = h x

private def Agrees (p q : Patch h r s) : Prop :=
  ∀ x ∈ p.D, x ∈ q.D ∧ q.f x = p.f x ∧ q.g x = p.g x

private theorem agrees_trans {p q t : Patch h r s} (hp : Agrees p q) (hq : Agrees q t) :
    Agrees p t := by
  intro x hx
  obtain ⟨hxq, hf, hg⟩ := hp x hx
  obtain ⟨hxt, hf', hg'⟩ := hq x hxq
  exact ⟨hxt, hf'.trans hf, hg'.trans hg⟩

private def swap (p : Patch h r s) : Patch h s r where
  D := p.D
  closed := p.closed
  f := p.g
  g := p.f
  cf := p.cg
  cg := p.cf
  nf := p.ng
  ng := p.nf
  prod x hx := (mul_comm _ _).trans (p.prod x hx)

private theorem enlarge_left (hX : DimLEOne X) (hh : Continuous h) (hr : Continuous r)
    (hprod : ∀ x, r x * s x = ‖h x‖) (p : Patch h r s)
    (K : Set X) (hK : IsClosed K) (hpos : ∀ x ∈ K, 0 < r x) :
    ∃ q : Patch h r s, Agrees p q ∧ K ⊆ q.D := by
  classical
  let I := p.D ∩ K
  have hc : ContinuousOn (fun x => (r x)⁻¹ • p.f x) I :=
    (hr.continuousOn.inv₀ (s := I) (fun x hx => (hpos x hx.2).ne')).smul
      (p.cf.mono inter_subset_left)
  let L : C(I, ℂ) := ⟨_, hc.domRestrict⟩
  have hL (x : I) : ‖L x‖ = 1 := by
    change ‖(r x.val)⁻¹ • p.f x.val‖ = 1
    have hrx := hpos x x.property.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrx),
      p.nf x x.property.1, inv_mul_cancel₀ hrx.ne']
  obtain ⟨U, hU, hUL⟩ := hX I (p.closed.inter hK) L hL
  let F (x : X) := r x • U x
  let G (x : X) := h x / F x
  have cF : Continuous F := hr.smul U.continuous
  have nF (x : X) (hx : x ∈ K) : ‖F x‖ = r x := by
    rw [show F x = r x • U x from rfl, norm_smul, hU, mul_one, Real.norm_eq_abs,
      abs_of_pos (hpos x hx)]
  have hne (x : X) (hx : x ∈ K) : F x ≠ 0 :=
    norm_ne_zero_iff.mp ((nF x hx).trans_ne (hpos x hx).ne')
  have cG : ContinuousOn G K := hh.continuousOn.div cF.continuousOn hne
  have nG (x : X) (hx : x ∈ K) : ‖G x‖ = s x := by
    unfold G
    rw [norm_div, nF x hx, ← hprod x, mul_div_cancel_left₀ _ (hpos x hx).ne']
  have mFG (x : X) (hx : x ∈ K) : F x * G x = h x := mul_div_cancel₀ _ (hne x hx)
  have eF (x : X) (hx : x ∈ p.D) (hxK : x ∈ K) : F x = p.f x := by
    have hu : U x = (r x)⁻¹ • p.f x := hUL ⟨x, hx, hxK⟩
    exact (congrArg (fun z => r x • z) hu).trans (smul_inv_smul₀ (hpos x hxK).ne' _)
  have eG (x : X) (hx : x ∈ p.D) (hxK : x ∈ K) : G x = p.g x := by
    apply mul_left_cancel₀ (hne x hxK)
    rw [mFG x hxK, eF x hx hxK, p.prod x hx]
  let f := p.D.piecewise p.f F
  let g := p.D.piecewise p.g G
  have hf : EqOn f p.f p.D := piecewise_eqOn _ _ _
  have hg : EqOn g p.g p.D := piecewise_eqOn _ _ _
  have hfK : EqOn f F K := by
    intro x hx
    by_cases hxp : x ∈ p.D
    · exact (hf hxp).trans (eF x hxp hx).symm
    · exact piecewise_eqOn_compl p.D p.f F hxp
  have hgK : EqOn g G K := by
    intro x hx
    by_cases hxp : x ∈ p.D
    · exact (hg hxp).trans (eG x hxp hx).symm
    · exact piecewise_eqOn_compl p.D p.g G hxp
  refine ⟨⟨p.D ∪ K, p.closed.union hK, f, g,
    (p.cf.congr hf).union_of_isClosed (cF.continuousOn.congr hfK) p.closed hK,
    (p.cg.congr hg).union_of_isClosed (cG.congr hgK) p.closed hK, ?_, ?_, ?_⟩,
    fun x hx => ⟨Or.inl hx, hf hx, hg hx⟩, subset_union_right⟩
  · rintro x (hx | hx)
    · rw [hf hx, p.nf x hx]
    · rw [hfK hx, nF x hx]
  · rintro x (hx | hx)
    · rw [hg hx, p.ng x hx]
    · rw [hgK hx, nG x hx]
  · rintro x (hx | hx)
    · rw [hf hx, hg hx, p.prod x hx]
    · rw [hfK hx, hgK hx, mFG x hx]

private theorem enlarge (hX : DimLEOne X) (hh : Continuous h) (hr : Continuous r)
    (hs : Continuous s) (hprod : ∀ x, r x * s x = ‖h x‖)
    (δ : ℝ) (hδ : 0 < δ) (p : Patch h r s) :
    ∃ q : Patch h r s, Agrees p q ∧ ∀ x, δ ≤ r x ∨ δ ≤ s x → x ∈ q.D := by
  obtain ⟨q, hpq, hq⟩ := enlarge_left hX hh hr hprod p {x | δ ≤ r x}
    (isClosed_le continuous_const hr) (fun _ hx => hδ.trans_le hx)
  obtain ⟨v, hqv, hv⟩ := enlarge_left hX hh hs (fun x => (mul_comm _ _).trans (hprod x))
    (swap q) {x | δ ≤ s x} (isClosed_le continuous_const hs) (fun _ hx => hδ.trans_le hx)
  have he : Agrees q (swap v) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hqv x hx
    exact ⟨h1, h3, h2⟩
  refine ⟨swap v, agrees_trans hpq he, ?_⟩
  rintro x (hx | hx)
  · exact (he x (hq hx)).1
  · exact hv hx

/-- At a zero of a prescribed modulus, no matching condition on phases is needed. -/
private theorem continuous_limit {F : X → ℂ} (hr : Continuous r)
    (hn : ∀ x, ‖F x‖ = r x) (hcont : ∀ x, 0 < r x → ContinuousAt F x) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : F x = 0
  · have ht : Tendsto r (𝓝 x) (𝓝 (r x)) := hr.continuousAt
    have hz : r x = 0 := by rw [← hn x, hx, norm_zero]
    rw [hz] at ht
    rw [ContinuousAt, hx, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hn] using ht
  · exact hcont x ((hn x) ▸ norm_pos_iff.mpr hx)

private theorem neighborhood_at {D : ℕ → Set X} (hr : Continuous r)
    (hd : ∀ n : ℕ, ∀ x, 1 / ((n : ℝ) + 1) ≤ r x → x ∈ D (n+1)) (x : X) (hx : 0 < r x) :
    ∃ n : ℕ, D n ∈ 𝓝 x := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  have hop : IsOpen {y | 1 / ((n : ℝ) + 1) < r y} := isOpen_lt continuous_const hr
  refine ⟨n+1, Filter.mem_of_superset (hop.mem_nhds hn) ?_⟩
  exact fun y hy => hd n y (le_of_lt hy)

end PhaseExtension

open PhaseExtension

/-- Extend a factorisation on a closed set, preserving both prescribed moduli. -/
theorem extend_pair {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hX : DimLEOne X) (h : X → ℂ) (r s : X → ℝ) (hh : Continuous h)
    (hr : Continuous r) (hs : Continuous s) (hr0 : ∀ x, 0 ≤ r x) (hs0 : ∀ x, 0 ≤ s x)
    (hprod : ∀ x, r x * s x = ‖h x‖) (S : Set X) (hS : IsClosed S) (f g : X → ℂ)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfr : ∀ x ∈ S, ‖f x‖ = r x) (hgs : ∀ x ∈ S, ‖g x‖ = s x)
    (hfg : ∀ x ∈ S, f x * g x = h x) :
    ∃ F G : X → ℂ, Continuous F ∧ Continuous G ∧ (∀ x, ‖F x‖ = r x) ∧
      (∀ x, ‖G x‖ = s x) ∧ (∀ x, F x * G x = h x) ∧ S.EqOn F f ∧ S.EqOn G g := by
  let p : Patch h r s := ⟨S, hS, f, g, hf, hg, hfr, hgs, hfg⟩
  choose step hstep using fun (n : ℕ) (q : Patch h r s) =>
    enlarge hX hh hr hs hprod (1 / ((n : ℝ) + 1)) (by positivity) q
  let a : ℕ → Patch h r s := Nat.rec (motive := fun _ => Patch h r s) p step
  have hagree {m n : ℕ} (hmn : m ≤ n) : Agrees (a m) (a n) := by
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ hx => ⟨hx, rfl, rfl⟩
    | succ n _ ih => exact agrees_trans ih (hstep n (a n)).1
  have coverR (x : X) (hx : 0 < r x) : ∃ n : ℕ, (a n).D ∈ 𝓝 x :=
    neighborhood_at (D := fun n => (a n).D) hr
      (fun n y hy => (hstep n (a n)).2 y (Or.inl hy)) x hx
  have coverS (x : X) (hx : 0 < s x) : ∃ n : ℕ, (a n).D ∈ 𝓝 x :=
    neighborhood_at (D := fun n => (a n).D) hs
      (fun n y hy => (hstep n (a n)).2 y (Or.inr hy)) x hx
  have hex (x : X) : ∃ b c : ℂ, ‖b‖ = r x ∧ ‖c‖ = s x ∧ b * c = h x ∧
      ∀ n, x ∈ (a n).D → b = (a n).f x ∧ c = (a n).g x := by
    by_cases hmem : ∃ n, x ∈ (a n).D
    · obtain ⟨m, hm⟩ := hmem
      refine ⟨(a m).f x, (a m).g x, (a m).nf x hm, (a m).ng x hm, (a m).prod x hm, ?_⟩
      intro n hn
      rcases le_total m n with hmn | hnm
      · obtain ⟨_, h1, h2⟩ := hagree hmn x hm
        exact ⟨h1.symm, h2.symm⟩
      · exact (hagree hnm x hn).2
    · have hzr : r x = 0 := by
        refine (hr0 x).eq_or_lt.elim Eq.symm fun hx => ?_
        obtain ⟨n, hn⟩ := coverR x hx
        exact (hmem ⟨n, mem_of_mem_nhds hn⟩).elim
      have hzs : s x = 0 := by
        refine (hs0 x).eq_or_lt.elim Eq.symm fun hx => ?_
        obtain ⟨n, hn⟩ := coverS x hx
        exact (hmem ⟨n, mem_of_mem_nhds hn⟩).elim
      have hzh : h x = 0 := norm_eq_zero.mp (by rw [← hprod, hzr, zero_mul])
      exact ⟨0, 0, by simp [hzr], by simp [hzs], by simp [hzh],
        fun n hn => (hmem ⟨n, hn⟩).elim⟩
  choose F G hFG using hex
  have he (n : ℕ) : (a n).D.EqOn F (a n).f ∧ (a n).D.EqOn G (a n).g :=
    ⟨fun x hx => ((hFG x).2.2.2 n hx).1, fun x hx => ((hFG x).2.2.2 n hx).2⟩
  have hF (x : X) := (hFG x).1
  have hG (x : X) := (hFG x).2.1
  refine ⟨F, G, continuous_limit hr hF ?_, continuous_limit hs hG ?_, hF, hG,
    fun x => (hFG x).2.2.1, (he 0).1, (he 0).2⟩
  · intro x hx
    obtain ⟨n, hn⟩ := coverR x hx
    exact ((a n).cf.congr (he n).1).continuousAt hn
  · intro x hx
    obtain ⟨n, hn⟩ := coverS x hx
    exact ((a n).cg.congr (he n).2).continuousAt hn

end OpenMultiplication
