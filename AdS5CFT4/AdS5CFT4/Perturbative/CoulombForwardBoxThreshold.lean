import AdS5CFT4.Perturbative.CoulombForwardBoxDCT

/-! Physical forward massive scalar-box threshold: the exact two
roots of M−sx(1−x), the a.e. cut support, and actual inverse-square
period imply the square-root velocity factor. No analytic continuation
of a low-energy Taylor series across its threshold has been assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombForward
open Real Filter Set MeasureTheory
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def beta(M s:ℝ):ℝ:=sqrt (1-4*M/s)
def lo(M s:ℝ):ℝ:=(1-beta M s)/2
def hi(M s:ℝ):ℝ:=(1+beta M s)/2

theorem beta_data {M s:ℝ}(P:0 < M)(S:4*M<s):
    0<beta M s ∧ beta M s<1 ∧ beta M s^2=1-4*M/s:=by
  have s0:0<s:=by linarith
  have E:0<1-4*M/s:=sub_pos.mpr ((div_lt_one s0).mpr S)
  have N:0<4*M/s:=by positivity
  unfold beta
  refine ⟨sqrt_pos.mpr E,?_,sq_sqrt E.le⟩
  have R:sqrt (1-4*M/s)<sqrt 1:=sqrt_lt_sqrt E.le (by linarith)
  simpa using R

theorem roots_data {M s:ℝ}(P:0 < M)(S:4*M<s):
    0<lo M s ∧ lo M s<hi M s ∧ hi M s<1 ∧
      lo M s*hi M s=M/s ∧ lo M s+hi M s=1 ∧ hi M s-lo M s=beta M s:=by
  obtain ⟨B,C,D⟩:=beta_data P S
  unfold lo hi
  refine ⟨by linarith,by linarith,by linarith,?_,by ring,by ring⟩
  rw [mul_div_assoc] at D
  nlinarith only [D]

theorem actual_discriminant {M s:ℝ}(P:0 < M)(S:4*M<s)(x:ℝ):
    M-s*x*(1-x)=s*(x-lo M s)*(x-hi M s):=by
  obtain ⟨L,H,U,V,W,Z⟩:=roots_data P S
  have SN:s≠0:=by linarith
  have E:s*(lo M s*hi M s)=M:=by rw [V];field_simp
  linear_combination -E+s*x*W

theorem sign_interval {M s:ℝ}(P:0 < M)(S:4*M<s)(x:ℝ):
    M-s*x*(1-x)<0 ↔ x∈Ioo (lo M s) (hi M s):=by
  obtain ⟨L,H,U,V,W,Z⟩:=roots_data P S
  rw [actual_discriminant P S]
  have S0:0<s:=by linarith
  constructor
  · intro N
    have A:lo M s<x:=by
      by_contra! Q
      have E:0 ≤ s*((x-lo M s)*(x-hi M s)):=
        mul_nonneg S0.le (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr Q) (sub_nonpos.mpr (Q.trans H.le)))
      rw [←mul_assoc] at E
      linarith
    have B:x<hi M s:=by
      by_contra! Q
      have E:0 ≤ s*(x-lo M s)*(x-hi M s):=
        mul_nonneg (mul_nonneg S0.le (sub_nonneg.mpr A.le)) (sub_nonneg.mpr Q)
      linarith
    exact ⟨A,B⟩
  · intro Q
    exact mul_neg_of_pos_of_neg (mul_pos S0 (sub_pos.mpr Q.1)) (sub_neg.mpr Q.2)

theorem boundary_ae {M s:ℝ}(P:0 < M)(S:4*M<s):
    ∀ᵐ x ∂μ,M-s*x*(1-x)≠0:=by
  have S0:s≠0:=by linarith
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (lo M s)),
    ae_restrict_of_ae (Measure.ae_ne volume (hi M s))] with x L H
  rw [actual_discriminant P S]
  exact mul_ne_zero (mul_ne_zero S0 (sub_ne_zero.mpr L)) (sub_ne_zero.mpr H)

theorem inverse_sq_period {l h:ℝ}(L:0<l)(H:l≤h):
    (∫x in l..h,(x^2)⁻¹)=l⁻¹-h⁻¹:=by
  have Z:(0:ℝ) ∉ uIcc l h:=by
    rw [uIcc_of_le H]
    intro X
    exact L.not_ge X.1
  have J:=integral_zpow (a:=l) (b:=h) (n:=(-2:ℤ))
    (Or.inr ⟨by norm_num,Z⟩)
  norm_num [zpow_neg] at J
  convert J using 1 <;> ring

theorem exact_period {M s:ℝ}(P:0 < M)(S:4*M<s):
    (∫x,cutValue M s x ∂μ)=Real.pi*beta M s/(s*M):=by
  obtain ⟨L,H,U,V,W,Z⟩:=roots_data P S
  let l:=lo M s; let h:=hi M s
  have L0:0<l:=L
  have H0:0<h:=lt_trans L H
  have S0:0<s:=by linarith
  have F:cutValue M s=(Ioo l h).indicator (fun x=>Real.pi/(s*x)^2):=by
    funext x
    unfold cutValue
    by_cases X:x∈Ioo l h
    · rw [if_pos ((sign_interval P S x).mpr X), indicator_of_mem X]
    · rw [if_neg (fun Y=>X ((sign_interval P S x).mp Y)), indicator_of_notMem X]
  rw [F,integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset
    (show Ioo l h ⊆ Ioo (0:ℝ) 1 from fun x X=>⟨L.trans X.1,X.2.trans U⟩),
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le H.le]
  have E:(fun x:ℝ=>Real.pi/(s*x)^2)=(fun x=>Real.pi/s^2*(x^2)⁻¹):=by
    funext x
    ring
  rw [E,intervalIntegral.integral_const_mul]
  have J:(∫x in l..h,(x^2)⁻¹)=l⁻¹-h⁻¹:=inverse_sq_period L0 H.le
  rw [J]
  have G:l⁻¹-h⁻¹=(h-l)/(l*h):=by field_simp [L0.ne',H0.ne'] <;>ring
  rw [G,show h-l=beta M s from Z,show l*h=M/s from V]
  field_simp [S0.ne',P.ne']

theorem physical_forward_cut {M s:ℝ}(P:0 < M)(S:4*M<s):
    Tendsto (fun e:ℝ=>(forward M s e).im) rightZero
      (𝓝 (Real.pi/(s*M)*sqrt (1-4*M/s))):=by
  have H:=actual_boundary_limit M s P (by linarith) (boundary_ae P S)
  rw [exact_period P S] at H
  unfold beta at H
  have E:Real.pi*sqrt (1-4*M/s)/(s*M)=Real.pi/(s*M)*sqrt (1-4*M/s):=by ring
  rwa [E] at H

#print axioms exact_period
#print axioms physical_forward_cut
end AdS5CFT4.Perturbative.CoulombForward
