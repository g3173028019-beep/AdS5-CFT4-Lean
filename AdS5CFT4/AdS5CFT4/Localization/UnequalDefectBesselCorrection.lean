import AdS5CFT4.Localization.ChiralBesselRecurrence
import AdS5CFT4.Localization.PlanarDefect
/-! The source normalization of all fixed-charge localized one-point
functions at the first additive strong-coupling correction. Reuse the
actual Bessel-series recurrence and the independently measured
semicircle endpoint derivative, not a formal asymptotic differentiation. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect
open ChiralEdgeLimit ChiralBesselRecurrence WilsonChiralBessel WilsonGenus

def modeRatio (j:ℕ)(x:ℝ):ℝ:=edgeI j (x^2)/edgeI 1 (x^2)

lemma ratio_den {u:ℝ}(U:0≤u):0<besselRatio u:=by
  have P:=planarL_pos (2*√u)
  simpa only [planarL,mul_div_cancel_left₀ _ (by norm_num:(2:ℝ)≠0),semicircle_laplace,sq_sqrt U] using P
lemma edge_one {x:ℝ}(X:0<x):edgeI 1 (x^2)=x*besselRatio (x^2):=by
  unfold edgeI
  rw [Real.sqrt_sq X.le,pow_one]
  rfl
lemma edge_one_ne {x:ℝ}(X:0<x):edgeI 1 (x^2)≠0:=by
  rw [edge_one X]
  exact mul_ne_zero X.ne' (ratio_den (sq_nonneg x)).ne'
lemma mode_one {x:ℝ}(X:0<x):modeRatio 1 x=1:=div_self (edge_one_ne X)
lemma mode_two {x:ℝ}(X:0<x):modeRatio 2 x=x*besselSlope (x^2)/besselRatio (x^2):=by
  unfold modeRatio
  rw [edge_one X,edgeI,Real.sqrt_sq X.le]
  change x^2*besselSlope (x^2)/(x*besselRatio (x^2))=_
  field_simp [X.ne',(ratio_den (sq_nonneg x)).ne']

lemma mode_step (j:ℕ){x:ℝ}(X:0<x):
    modeRatio (j+2) x=modeRatio j x-((j:ℝ)+1)/x*modeRatio (j+1) x:=by
  unfold modeRatio
  rw [mode_rec j (sq_pos_of_pos X),Real.sqrt_sq X.le]
  ring

lemma response_value {x:ℝ}(X:0<x):
    circleResponse (fun u↦besselRatio (u/4)) (4*x^2)=
      x^2/(2*π^2)*besselSlope (x^2)/besselRatio (x^2):=by
  let l:ℝ:=4*x^2
  have U:0<l/4:=by dsimp [l];positivity
  have V:HasDerivAt (fun u:ℝ=>u/4) (1/4) l := (hasDerivAt_id' l).div_const 4
  have J:HasDerivAt besselRatio (besselSlope (l/4)) (l/4):=bessel_hasDeriv U
  have P:HasDerivAt (fun u:ℝ=>besselRatio (u/4)) (besselSlope (l/4)*(1/4)) l :=by
    change HasDerivAt (besselRatio ∘ (fun u:ℝ=>u/4)) (besselSlope (l/4)*(1/4)) l
    exact J.comp l V
  have A:0<besselRatio (l/4):=ratio_den U.le
  have Q:HasDerivAt (fun u:ℝ=>log (besselRatio (u/4))) ((besselSlope (l/4)*(1/4))/besselRatio (l/4)) l:=
    P.log A.ne'
  change l/(2*π^2)*deriv (fun u:ℝ=>log (besselRatio (u/4))) l=_
  rw [Q.deriv]
  dsimp [l]
  rw [show (4*x^2:ℝ)/4=x^2 by ring]
  ring

theorem mode_two_correction:
    Tendsto (fun x:ℝ ↦x*(modeRatio 2 x-1)) atTop (𝓝 (-3/4)):=by
  have T:= (planar_response_strong.comp
      ((tendsto_pow_atTop (α:=ℝ) (by decide:2≠0)).const_mul_atTop (by norm_num:0<(4:ℝ)))).const_mul (2*π^2)
  have C:(2*π^2)*(-3/(8*π^2))=(-3/4:ℝ):=by field_simp [pi_ne_zero] <;> norm_num
  rw [C] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  simp only [Function.comp_apply,show (4*x^2:ℝ)=(2*x)^2 by ring,Real.sqrt_sq (by positivity:0≤2*x)]
  rw [show (2*x)^2=(4:ℝ)*x^2 by ring,response_value X,mode_two X]
  field_simp [pi_ne_zero]
  ring

lemma read_ratio (j:ℕ){c:ℝ}
    (H:Tendsto (fun x:ℝ↦x*(modeRatio j x-1)) atTop (𝓝 c)):
    Tendsto (modeRatio j) atTop (𝓝 1):=by
  have T:=(H.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_add 1
  simp only [mul_zero,add_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  change 1+(x*(modeRatio j x-1))*x⁻¹=modeRatio j x
  field_simp [X.ne']
  ring

theorem all_mode_correction (n:ℕ):
    Tendsto (fun x:ℝ ↦x*(modeRatio (n+1) x-1)) atTop
      (𝓝 (-(((n:ℝ)+1)^2-1)/4)):=by
  induction n using Nat.twoStepInduction with
  | zero=>
    simp only [Nat.cast_zero,zero_add,one_pow,sub_self,neg_zero,zero_div]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
    simp [mode_one X]
  | one=>norm_num;simpa only [neg_div] using mode_two_correction
  | more n h0 h1=>
    have R:=read_ratio (n+2) h1
    have T:=h0.sub (R.const_mul ((n:ℝ)+2))
    have E:-(((n:ℝ)+1)^2-1)/4-((n:ℝ)+2)*1= -(((n:ℝ)+2+1)^2-1)/4:=by ring
    rw [E] at T
    simp only [Nat.cast_add,Nat.cast_ofNat]
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
    change x*(modeRatio (n+1) x-1)-((n:ℝ)+2)*modeRatio (n+2) x=_
    rw [show n+2+1=(n+1)+2 by omega,mode_step (n+1) X, Nat.cast_add,Nat.cast_one,
      show n+1+1=n+2 by omega]
    field_simp [X.ne']
    ring

#print axioms mode_two_correction
#print axioms all_mode_correction
end AdS5CFT4.Localization.UnequalDefect
