import AdS5CFT4.Localization.WilsonDoubleScalePrefactor
import AdS5CFT4.Localization.SymmetricD3Slope
import Mathlib.Analysis.Calculus.LHopital
/-! The independent previously checked flux-balanced D3 circular
action is compared in the same small-κ moving regime. Its finite
cubic correction agrees with the complete critical matrix ratio.
This comparison is not a derivation of every quantum string genus,
nor of the validity of a probe approximation at sub-stringy radius. -/
open Filter Real Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonDoubleScale
open HighWinding (density)
theorem cubic_density:Tendsto (fun x:ℝ↦(density x-4*x)/x^3) (𝓝[≠] (0:ℝ)) (𝓝 (2/3)):=by
  have D(x:ℝ):HasDerivAt (fun y↦density y-4*y) (4*sqrt (1+x^2)-4) x:=by
    simpa using (SymmetricD3Slope.density_D x).fun_sub ((hasDerivAt_id' x).const_mul 4)
  have T:Tendsto (fun x:ℝ↦4/(3*(sqrt (1+x^2)+1))) (𝓝 (0:ℝ)) (𝓝 (2/3)):=by
    have P: ContinuousAt (fun x:ℝ↦4/(3*(sqrt (1+x^2)+1))) (0:ℝ):=by fun_prop (disch:=norm_num)
    have K:=P.tendsto
    norm_num at K
    exact K
  apply HasDerivAt.lhopital_zero_nhdsNE (f':=fun x↦4*sqrt (1+x^2)-4) (g':=fun x:ℝ↦3*x^2)
  · exact Eventually.of_forall D
  · exact Eventually.of_forall (fun x↦by simpa using (hasDerivAt_pow 3 x))
  · filter_upwards [self_mem_nhdsWithin] with x X
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ X)
  · simpa [density] using (D 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  · have C:Continuous (fun x:ℝ↦x^3):=by fun_prop
    simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  · refine (T.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x X
    have Q:0<sqrt (1+x^2)+1:=by positivity
    have R:=sq_sqrt (show 0≤1+x^2 by positivity)
    have X0:x≠0:=X
    field_simp [X0,Q.ne']
    nlinarith [R]
def braneK(n:ℕ)(a:ℝ):ℝ:=a/(2*n)
def actionDifference(n:ℕ)(a:ℝ):ℝ:=(n:ℝ)*density (braneK n a)-2*a
theorem classical_match {a:ℕ→ℝ}{c:ℝ}(H:Regime a c):
    Tendsto (fun n:ℕ↦actionDifference n (a n)) atTop (𝓝 (c/12)):=by
  have K:Tendsto (fun n:ℕ↦braneK n (a n)) atTop (𝓝 0):=by
    have T:=(ratio_zero H).div_const 2
    norm_num at T
    refine T.congr ?_
    intro n;unfold braneK;ring
  have K' : Tendsto (fun n:ℕ↦braneK n (a n)) atTop (𝓝[≠] (0:ℝ)):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨K,?_⟩
    filter_upwards [H.high.eventually_gt_atTop (0:ℝ),eventually_ge_atTop 1] with n A N
    have P:0<braneK n (a n):=by unfold braneK;positivity
    exact P.ne'
  have T:=((H.cube.div_const 8).mul (cubic_density.comp K'))
  have L: c/8*(2/3)=c/12:=by ring
  rw [L] at T
  refine T.congr' ?_
  filter_upwards [H.high.eventually_gt_atTop (0:ℝ),eventually_ge_atTop 1] with n A N
  have P:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  have Q:0<braneK n (a n):=by unfold braneK;positivity
  simp only [Function.comp_apply]
  unfold actionDifference
  have E:(a n)^3/(n:ℝ)^2/8=(n:ℝ)*(braneK n (a n))^3:=by unfold braneK;field_simp <;> norm_num
  rw [E]
  field_simp [P.ne',Q.ne']
  unfold braneK
  field_simp [P.ne'] <;>ring
theorem physical_window {lam:ℕ→ℝ}{ξ:ℝ}(L:Tendsto lam atTop atTop)
    (D:Tendsto (fun n:ℕ↦(sqrt (lam n))^3/(n:ℝ)^2) atTop (𝓝 ξ)):
    Tendsto (fun n:ℕ↦wilsonSU n (sqrt (lam n/(4*n)))/besselRatio (lam n/4)) atTop
      (𝓝 (exp (ξ/96))) ∧
    Tendsto (fun n:ℕ↦actionDifference n (sqrt (lam n)/2)) atTop (𝓝 (ξ/96)):=by
  let a : ℕ→ℝ := fun n↦sqrt (lam n)/2
  have H:Regime a (ξ/8):=by
    refine ⟨(Real.tendsto_sqrt_atTop.comp L).atTop_div_const (by norm_num),?_⟩
    have J:=D.div_const 8
    exact J.congr (fun n↦by unfold a;ring)
  refine ⟨?_,?_⟩
  · have T:=actual_ratioSU H
    rw [show ξ/8/12=ξ/96 by ring] at T
    refine T.congr' ?_
    filter_upwards [L.eventually_gt_atTop (0:ℝ)] with n P
    unfold a Z
    rw [div_pow,sq_sqrt P.le]
    norm_num
    congr 2;ring
  · have T:=classical_match H
    rwa [show ξ/8/12=ξ/96 by ring] at T
#print axioms physical_window
end AdS5CFT4.Localization.WilsonDoubleScale
