import AdS5CFT4.Localization.MassKernel
/-! # Differentiating the true zero-instanton one-loop determinant
Uniform convergence of the derivative series is local on each compact
interval in x, not uniform on all of ℝ. The global curvature estimates
are retained for integration over the unbounded Gaussian ensemble. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MassKernel

theorem ell_deriv (x : ℝ) : HasDerivAt ell (slope x) x := by
  let R := |x|+1
  have rp : 0<R := by unfold R;positivity
  apply hasDerivAt_tsum_of_isPreconnected (t:=Ioo (-R) R) (y₀:=0)
    ((sum_moment (by decide : 1<3)).mul_left (2*R^3)) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ da n y)
  · intro j y hy
    have le : |y|≤R := (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
    refine (slope_norm j y).trans ?_
    have H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) le 3) (by norm_num : (0:ℝ)≤2))
      (pow_nonneg (p_pos j).le 3)
    exact H.trans_eq (by ring)
  · constructor <;> linarith
  · simp [a]
  · exact ⟨by unfold R;linarith [neg_abs_le x],by unfold R;linarith [le_abs_self x]⟩

theorem slope_deriv (x : ℝ) : HasDerivAt slope (-kernel x) x := by
  let R := |x|+1
  have rp : 0<R := by unfold R;positivity
  unfold kernel;rw [←tsum_neg]
  apply hasDerivAt_tsum_of_isPreconnected (t:=Ioo (-R) R) (y₀:=0)
    ((sum_moment (by decide : 1<2)).mul_left (3*R)) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ da' n y)
  · intro j y hy;rw [norm_neg,norm_eq_abs,abs_of_nonneg (mode_bounds j y).1]
    have le : |y|≤R := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
    refine (mode_bounds j y).2.2.trans ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ)≤3))
      (sq_nonneg (p j))).trans_eq (by ring)
  · constructor <;> linarith
  · simp [a']
  · exact ⟨by unfold R;linarith [neg_abs_le x],by unfold R;linarith [le_abs_self x]⟩

theorem ell_even (x : ℝ) : ell (-x)=ell x := by simp [ell,a]
theorem slope_odd (x : ℝ) : slope (-x)= -slope x := by
  unfold slope;rw [←tsum_neg];apply tsum_congr;intro j;unfold a';ring
theorem kernel_even (x : ℝ) : kernel (-x)=kernel x := by simp [kernel,curvature]
@[simp] theorem ell_zero : ell 0=0 := by simp [ell,a]
@[simp] theorem slope_zero : slope 0=0 := by simp [slope,a']
@[simp] theorem kernel_zero : kernel 0=0 := by simp [kernel,curvature]

theorem mode_remainder (j : ℕ) (x : ℝ) :
    0≤6*x^2/(p j)^3-curvature j x ∧
    6*x^2/(p j)^3-curvature j x≤10*x^4/(p j)^5 ∧
    0≤curvature j x-6*x^2/(p j)^3+10*x^4/(p j)^5 ∧
    curvature j x-6*x^2/(p j)^3+10*x^4/(p j)^5≤14*x^6/(p j)^7 := by
  have P := p_pos j
  have d : 0<(p j)^2+x^2 := by positivity
  refine ⟨sub_nonneg.mpr (mode_bounds j x).2.1,?_,?_,?_⟩ <;> unfold curvature <;> field_simp <;>
    nlinarith only [show 0≤(p j)^2*x^6 by positivity,show 0≤x^8 by positivity,
      show 0≤(p j)^2*x^8 by positivity,show 0≤x^10 by positivity]

theorem perturbative_band (x : ℝ) :
    0≤kernel x-6*x^2*moment 3+10*x^4*moment 5 ∧
    kernel x-6*x^2*moment 3+10*x^4*moment 5≤14*x^6*moment 7 := by
  let f := fun j ↦ curvature j x
  have C := (sum_moment (by decide : 1<3)).mul_left (6*x^2)
  have D := (sum_moment (by decide : 1<5)).mul_left (10*x^4)
  have E := (sum_moment (by decide : 1<7)).mul_left (14*x^6)
  have S : Summable f := Summable.of_nonneg_of_le (fun j ↦(mode_bounds j x).1)
    (fun j ↦ (mode_bounds j x).2.1.trans_eq (by ring)) C
  have R := (S.sub C).add D
  have point (j : ℕ) : 0≤(f j-6*x^2*(1/p j^3)+10*x^4*(1/p j^5)) ∧
    f j-6*x^2*(1/p j^3)+10*x^4*(1/p j^5)≤14*x^6*(1/p j^7) := by
    simpa only [div_eq_mul_inv,one_mul,f] using (mode_remainder j x).2.2
  have l := tsum_nonneg (L:=SummationFilter.unconditional ℕ) (fun j ↦(point j).1)
  have h := R.tsum_le_tsum (fun j ↦(point j).2) E
  simp only [Pi.add_apply,Pi.sub_apply, (S.sub C).tsum_add D,S.tsum_sub C,tsum_mul_left] at h l
  exact ⟨l,h⟩
#print axioms slope_deriv
#print axioms perturbative_band
end AdS5CFT4.Localization.MassKernel
