import AdS5CFT4.Localization.DyonicGradientMetric
import AdS5CFT4.Localization.MagneticCircle
/-! Quantitative rank-one global-form line check: the original SO(3)+
minimal magnetic circle and SU(2) fundamental electric circle have
independent measured formulas. Their actual log-gradient norm in
the upper-half-plane is the same electric response at the dual
effective source. The physical defect Ward interpretation remains
the previously identified input, and general (p,q) quantum lines
are not asserted by the universal classical source identity. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.DyonicGradient
def shape(s:ℝ):ℝ:=log (exp (s/4)*(1+s/2))
def slope(s:ℝ):ℝ:=1/4+1/(s+2)
lemma shape_jet{s:ℝ}(S:0<s):HasDerivAt shape (slope s) s:=by
  have P:0<1+s/2:=by positivity
  have A:=((hasDerivAt_id' s).div_const 2).const_add 1
  have J:=((hasDerivAt_id' s).div_const 4).fun_add (A.log P.ne')
  have E:shape =ᶠ[𝓝 s] (fun t:ℝ↦t/4+log (1+t/2)):=by
    filter_upwards [lt_mem_nhds S] with t T
    rw [shape,Real.log_mul (exp_ne_zero _) (by positivity),Real.log_exp]
  convert J.congr_of_eventuallyEq E using 1
  unfold slope
  field_simp [P.ne',show s+2≠0 by positivity]
  <;>ring
lemma electric_response {s:ℝ}(S:0<s):
    circleResponse (circleSU 2) (8*s)=s/(2*π^2)*slope s:=by
  rw [responseSU_subtract (by decide) (by positivity),responseU_exact (by decide) (by positivity)]
  have E:8*s/(4*(2:ℝ))=s:=by ring
  norm_num [E,associatedAtNeg,assocSlope,Finset.sum_range_succ,slope]
  field_simp [pi_ne_zero,show s+2≠0 by positivity]
  <;> ring
lemma minimal_source(x:ℝ){y:ℝ}(Y:0<y):
    source 0 1 x y=MagneticCircle.u x y:=by
  unfold source MagneticCircle.u
  field_simp [Y.ne']
  ring
lemma magnetic_shape(x:ℝ){y:ℝ}(Y:0<y):
    log (MagneticCircle.magnetic x y)=shape (source 0 1 x y):=by
  rw [MagneticCircle.exact Y,minimal_source x Y]
  rfl
def actualMag(x y:ℝ):ℝ:=log (MagneticCircle.magnetic x y)
lemma magnetic_dx(x:ℝ){y:ℝ}(Y:0<y):
    deriv (fun a↦actualMag a y) x=deriv (fun a↦shape (source 0 1 a y)) x:=by
  exact congrArg (fun f:ℝ→ℝ↦deriv f x) (funext fun a↦magnetic_shape a Y)
lemma magnetic_dy(x:ℝ){y:ℝ}(Y:0<y):
    deriv (actualMag x) y=deriv (fun b↦shape (source 0 1 x b)) y:=by
  have E:actualMag x =ᶠ[𝓝 y] (fun b↦shape (source 0 1 x b)):=by
    filter_upwards [lt_mem_nhds Y] with b B
    exact magnetic_shape x B
  exact E.deriv_eq
theorem actual_magnetic_metric(x:ℝ){y:ℝ}(Y:0<y):
    hyperGradientSq actualMag x y=(2*π^2*circleResponse (circleSU 2) (8*source 0 1 x y))^2:=by
  have S:=source_positive (p:=0) (q:=1) (Or.inr one_ne_zero) x Y
  have H:=shape_gradient 0 1 x Y (shape_jet S)
  unfold hyperGradientSq at *
  rw [magnetic_dx x Y,magnetic_dy x Y,H,electric_response S]
  field_simp [pi_ne_zero] <;> ring
def actualElec(x y:ℝ):ℝ:=log (circleSU 2 (8*(π/y)))
lemma electric_shape(x:ℝ){y:ℝ}(Y:0<y):
    actualElec x y=shape (source 1 0 x y):=by
  have S:source 1 0 x y=π/y:=by simp [source,div_eq_mul_inv]
  rw [actualElec,MagneticCircle.su2_electric (by positivity),S]
  rfl
theorem actual_electric_metric(x:ℝ){y:ℝ}(Y:0<y):
    hyperGradientSq actualElec x y=(2*π^2*circleResponse (circleSU 2) (8*source 1 0 x y))^2:=by
  have S:=source_positive (p:=1) (q:=0) (Or.inl one_ne_zero) x Y
  have H:=shape_gradient 1 0 x Y (shape_jet S)
  have E:(fun a↦actualElec a y)=(fun a↦shape (source 1 0 a y)):=funext fun a↦electric_shape a Y
  have F:actualElec x =ᶠ[𝓝 y] (fun b↦shape (source 1 0 x b)):=by
    filter_upwards [lt_mem_nhds Y] with b B
    exact electric_shape x B
  unfold hyperGradientSq at *
  rw [E,F.deriv_eq,H,electric_response S]
  field_simp [pi_ne_zero] <;> ring
#print axioms actual_magnetic_metric
#print axioms actual_electric_metric
end AdS5CFT4.Localization.DyonicGradient
