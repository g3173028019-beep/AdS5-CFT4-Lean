import AdS5CFT4.Localization.SurfaceWilsonMovingPlanar
import AdS5CFT4.Localization.StrongCoupling

/-! Ordered strong-coupling follow-up of the actual Levi planar result.
The largest filling contributes its true Bessel edge coefficient; for
complex holonomy phases equally large blocks can cancel that coefficient.
This does not require claiming an independent generic bubbling solution.
-/
noncomputable section
open Filter Finset Real
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceWilson

def normalizedBlock (m a L : ℝ) : ℝ :=
  L*sqrt L*exp (-m*L)*besselRatio ((a*L/2)^2)

theorem rescale_block {m a L : ℝ} (A : 0<a) (S : 0<L) :
    normalizedBlock m a L =
      (a*L*sqrt (a*L)*exp (-(a*L))*besselRatio ((a*L/2)^2)) *
        (1/(a*sqrt a))*exp (-(m-a)*L) := by
  unfold normalizedBlock
  rw [sqrt_mul A.le,show -(m-a)*L= -m*L+a*L by ring]
  have E : exp (-(a*L))*exp (-m*L+a*L)=exp (-m*L) := by rw [←exp_add];congr 1;ring
  rw [show a*L*(sqrt a*sqrt L)*exp (-(a*L))*besselRatio ((a*L/2)^2)*(1/(a*sqrt a))*exp (-m*L+a*L)=
    (L*sqrt L*besselRatio ((a*L/2)^2))*(exp (-(a*L))*exp (-m*L+a*L)) by
     field_simp [A.ne',(Real.sqrt_pos.2 A).ne'] <;>ring,
    E]
  ring

theorem normalizedBlock_limit {m a : ℝ} (A : 0<a) (H : a≤m) :
    Tendsto (normalizedBlock m a) atTop (𝓝 (if a=m then sqrt (2/π)/(a*sqrt a) else 0)) := by
  have B:=((planar_strong_edge.comp (tendsto_id.const_mul_atTop A)).div_const (a*sqrt a))
  have C : Tendsto (fun L:ℝ ↦exp (-(m-a)*L)) atTop (𝓝 (if a=m then 1 else 0)) := by
    split_ifs with D
    · subst m;simp
    · have Q:0<m-a:=sub_pos.mpr (lt_of_le_of_ne H D)
      have E':Tendsto (fun L:ℝ ↦ (m-a)*L) atTop atTop:=tendsto_id.const_mul_atTop Q
      have T:=Real.tendsto_exp_neg_atTop_nhds_zero.comp E'
      have F : ((fun x:ℝ ↦exp (-x)) ∘ fun L:ℝ ↦(m-a)*L)=fun L:ℝ ↦exp (-(m-a)*L) := by
        funext L;simp only [Function.comp_apply,neg_mul]
      rw [F] at T
      exact T
  have E := B.mul C
  have D : (sqrt (2/π)/(a*sqrt a))*(if a=m then 1 else 0)=
      (if a=m then sqrt (2/π)/(a*sqrt a) else 0) := by split_ifs <;> simp
  rw [D] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L S
  rw [rescale_block A S]
  simp only [Function.comp_apply,id_eq,div_eq_mul_inv]
  ring

variable {ι : Type*} [Fintype ι]

/-- L=2√(λ A₁A₂/A²), a_l=√ν_l. All blocks share the same
leading scale m=max_l a_l. The exact leading coefficient is a
complex sum over maximal filling blocks, not a sum of magnitudes. -/
theorem dominant_leading {a : ι → ℝ} {m : ℝ} (P : ∀l,0≤a l) (H : ∀l,a l≤m)
    (c : ι → ℂ) :
    Tendsto (fun L:ℝ ↦(L*sqrt L*exp (-m*L):ℂ) *
      ∑l,(a l:ℂ)^2*c l*(besselRatio ((a l*L/2)^2):ℂ))
      atTop
      (𝓝 (∑l,if a l=m ∧ a l>0 then (sqrt (2/π)*sqrt (a l):ℂ)*c l else 0)) := by
  have T (l : ι) : Tendsto (fun L:ℝ ↦ (a l:ℂ)^2*c l*
      (normalizedBlock m (a l) L:ℂ)) atTop
      (𝓝 (if a l=m ∧ a l>0 then (sqrt (2/π)*sqrt (a l):ℂ)*c l else 0)) := by
    by_cases Q:0<a l
    · have E:=((Complex.continuous_ofReal.tendsto _).comp (normalizedBlock_limit Q (H l))).const_mul ((a l:ℂ)^2*c l)
      have W : (a l:ℂ)^2*c l*(Complex.ofReal (if a l=m then sqrt (2/π)/(a l*sqrt (a l)) else 0)) =
        (if a l=m ∧ a l>0 then (sqrt (2/π)*sqrt (a l):ℂ)*c l else 0) := by
        by_cases M:a l=m
        · rw [if_pos M,if_pos ⟨M,Q⟩]
          push_cast
          have A: (a l:ℂ)≠0:=by exact_mod_cast Q.ne'
          have S: (sqrt (a l):ℂ)≠0:=by exact_mod_cast (sqrt_pos.2 Q).ne'
          have Sq: (sqrt (a l):ℂ)^2=(a l:ℂ):=by exact_mod_cast sq_sqrt Q.le
          field_simp [A,S]
          linear_combination -c l*Sq
        · simp [M]
      rw [W] at E
      exact E
    · have Z:a l=0:=le_antisymm (le_of_not_gt Q) (P l)
      simp [Z]
  have E:=tendsto_finsetSum univ (fun l _ ↦ T l)
  apply E.congr'
  filter_upwards with L
  rw [mul_sum]
  apply sum_congr rfl;intro l _
  unfold normalizedBlock
  push_cast
  ring

#print axioms normalizedBlock_limit
#print axioms dominant_leading
end AdS5CFT4.Localization.SurfaceWilson
