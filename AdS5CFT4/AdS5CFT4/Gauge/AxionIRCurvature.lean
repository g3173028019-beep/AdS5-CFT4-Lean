import AdS5CFT4.Gauge.AxionIRFrame
import AdS5CFT4.Gauge.MagneticWallGeometry
/-! Full physical five-dimensional Einstein rows of the selected
proper-radial axion IR solution. Earlier generic metric-derived
Ricci tensor is reused at the actual new first and second warp
jets. No fitted background coefficients or magnetic source. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionIR
open Real
open AdS5CFT4.Gauge.MagneticWall (diag grid ch ch1 ric actual_connection_jet ricci_rr ricci_ff ricci_rf)
abbrev Ax:=Fin 4
abbrev Dir:=Option Ax
def factors(a h ρ:ℝ):Ax→ℝ:=![-(n h ρ)^2,(z a h ρ)^2,(w h ρ)^2,(w h ρ)^2]
def slopes(ρ:ℝ):Ax→ℝ:=![(κ-c)*x ρ+c/x ρ,(2/3)*κ*x ρ,κ*x ρ,κ*x ρ]
def accel(ρ:ℝ):Ax→ℝ:=![(κ-c)*xd ρ-c*xd ρ/(x ρ)^2,(2/3)*κ*xd ρ,κ*xd ρ,κ*xd ρ]
def theta(ρ:ℝ):ℝ:=∑i:Ax,slopes ρ i
theorem actual_metric_jets {h ρ:ℝ}(hh:0<h)(hr:0<ρ)(a:ℝ)(i:Ax):
    HasDerivAt (fun ρ=>factors a h ρ i) (2*factors a h ρ i*slopes ρ i) ρ:=by
  fin_cases i
  · apply ((n_log_jet hh hr).pow 2).neg.congr_deriv
    norm_num [factors,slopes];ring
  · apply ((z_jet hh a ρ).pow 2).congr_deriv
    norm_num [factors,slopes];ring
  all_goals apply ((w_jet h ρ).pow 2).congr_deriv <;>norm_num [factors,slopes] <;>ring
theorem actual_slope_jets {ρ:ℝ}(hr:0<ρ)(i:Ax):
    HasDerivAt (fun ρ=>slopes ρ i) (accel ρ i) ρ:=by
  fin_cases i
  · have J:=((x_jet ρ).const_mul (κ-c)).add ((hasDerivAt_const ρ c).div (x_jet ρ) (x_pos hr).ne')
    apply J.congr_deriv
    norm_num [accel];ring
  · simpa [slopes,accel] using (x_jet ρ).const_mul ((2/3)*κ)
  all_goals simpa [slopes,accel] using (x_jet ρ).const_mul κ
theorem original_connection_jets {h ρ:ℝ}(hh:0<h)(hr:0<ρ)(a:ℝ)(i j k:Dir):
    HasDerivAt (fun t=>ch (factors a h t) (slopes t) i j k)
      (ch1 (factors a h ρ) (slopes ρ) (accel ρ) i j k) ρ:=
    actual_connection_jet (accel ρ) (actual_metric_jets hh hr a) (actual_slope_jets hr) i j k
theorem theta_actual (ρ:ℝ):theta ρ=c*(x ρ+1/x ρ):=by
  unfold theta slopes
  norm_num [Fin.sum_univ_succ,c]
  ring
theorem actual_tangential_rows {ρ:ℝ}(hr:0<ρ)(i:Ax):
    accel ρ i+theta ρ*slopes ρ i=if i=1 then 8/3 else 4:=by
  have X:(x ρ)≠0:=(x_pos hr).ne'
  have K:κ^2=12/11:=ksq
  rw [theta_actual]
  fin_cases i <;>norm_num [accel,slopes,xd,c] <;>
    field_simp [X] <;>ring_nf <;>nlinarith only [K,congrArg (fun t:ℝ=>t*(x ρ)^2) K,
      congrArg (fun t:ℝ=>t*(x ρ)^4) K]
theorem actual_radial_row {ρ:ℝ}(hr:0<ρ):
    - (∑i:Ax,accel ρ i)-(∑i:Ax,(slopes ρ i)^2)+4=((2/3)*κ*x ρ)^2/2:=by
  have X:(x ρ)≠0:=(x_pos hr).ne'
  have K:κ^2=12/11:=ksq
  norm_num [accel,slopes,xd,c,Fin.sum_univ_succ]
  field_simp [X]
  ring_nf
  nlinarith only [K,congrArg (fun t:ℝ=>t*(x ρ)^2) K,congrArg (fun t:ℝ=>t*(x ρ)^4) K]
def dilGrad(a h ρ:ℝ)(i:Dir):ℝ:=if i=none then deriv (φ a h) ρ else 0
def axGrad(a:ℝ)(i:Dir):ℝ:=if i=some 1 then a else 0
def traceSource(a h ρ:ℝ)(i j:Dir):ℝ:=
  (dilGrad a h ρ i*dilGrad a h ρ j+exp (2*φ a h ρ)*axGrad a i*axGrad a j)/2
theorem actual_original_Einstein {a h ρ:ℝ}(ha:a≠0)(hh:0<h)(hr:0<ρ)(i j:Dir):
    ric (factors a h ρ) (slopes ρ) (accel ρ) i j+4*grid (factors a h ρ) i j=traceSource a h ρ i j:=by
  have E:exp (2*φ a h ρ)*a^2=8/3*(z a h ρ)^2:=
    (div_eq_iff (by positivity [z_pos hh a ρ])).mp (actual_axion_const ha hh ρ)
  rcases i with (_|i) <;>rcases j with (_|j)
  · rw [ricci_rr]
    simp [grid,diag,traceSource,dilGrad,axGrad,(φ_jet hh a ρ).deriv]
    simpa [pow_two] using actual_radial_row hr
  · rw [(ricci_rf _ _ _ j).1]
    simp [grid,traceSource,dilGrad,axGrad]
  · rw [(ricci_rf _ _ _ i).2]
    simp [grid,traceSource,dilGrad,axGrad]
  · rw [ricci_ff]
    by_cases q:i=j
    · subst j
      rw [if_pos rfl,show (∑i:Ax,slopes ρ i)=theta ρ from rfl,actual_tangential_rows hr i]
      fin_cases i <;>norm_num [grid,diag,factors,traceSource,dilGrad,axGrad] <;>try ring
      rw [show φ a h ρ*2=2*φ a h ρ by ring,E]
      ring
    · rw [if_neg q]
      simp [grid,traceSource,dilGrad,axGrad,q]
      by_cases hi:i=1 <;>by_cases hj:j=1 <;>simp_all
#print axioms actual_metric_jets
#print axioms original_connection_jets
#print axioms actual_tangential_rows
#print axioms actual_radial_row
#print axioms actual_original_Einstein
end AdS5CFT4.Gauge.AxionIR
