import AdS5CFT4.Localization.SurfaceBubbleStringRay
import AdS5CFT4.Localization.SusyRenyiWilsonGauge
/-! Per-Levi-block classical F1 exponent versus the independently
measured planar Gaussian semicircle/Bessel trace. The source
parameters and two-form periods are the original physical input
of 0805.4199 (4.9). Only the positive stable classical branch's
leading exponential is compared, not the quantum prefactor or
complex phase cancellations between different blocks. -/
noncomputable section
open Real Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBubbleString

def direction(θ ψ:ℝ):Fin 3 → ℝ:=![sin θ*cos ψ,sin θ*sin ψ,cos θ]
theorem direction_unit(θ ψ:ℝ):sqLength (direction θ ψ)=1:=by
  unfold sqLength direction
  simp [Fin.sum_univ_three]
  nlinarith [congrArg (fun x:ℝ=>sin θ^2*x) (sin_sq_add_cos_sq ψ),sin_sq_add_cos_sq θ]

def sourcePosition(u a β γ:ℝ):Fin 3 → ℝ:=![2*π*β/u,2*π*γ/u,a]

def scalarShift(θ ψ β γ:ℝ):ℝ:=2*π*sin θ*(β*cos ψ+γ*sin ψ)

def holonomy(α:ℝ):ℂ:=Complex.exp ((2*π*α:ℝ)*Complex.I)

def exponent(u a θ ψ β γ:ℝ):ℝ:=u*a*cos θ+scalarShift θ ψ β γ

theorem geometric_exponent(u a θ ψ β γ:ℝ)(U:u ≠ 0):
    u*dot (direction θ ψ) (sourcePosition u a β γ)=exponent u a θ ψ β γ:=by
  unfold dot direction sourcePosition exponent scalarShift
  simp [Fin.sum_univ_three]
  field_simp [U] <;> ring


theorem reflected_exponent(u a θ ψ β γ:ℝ)(U:u ≠ 0):
    u*dot (direction θ ψ) (mirror (sourcePosition u a β γ))= -u*a*cos θ+scalarShift θ ψ β γ:=by
  rw [mirror_dot]
  unfold direction sourcePosition scalarShift
  simp
  field_simp [U] <;> ring


theorem original_action_limit(u a θ ψ β γ:ℝ)(U:0 < u):
    Tendsto (fun t=>u*renorm (direction θ ψ) (sourcePosition u a β γ) t) (𝓝[>] (0:ℝ))
      (𝓝 (-exponent u a θ ψ β γ)):=by
  simpa only [mul_neg,geometric_exponent u a θ ψ β γ U.ne'] using
    (renorm_limit (direction θ ψ) (sourcePosition u a β γ) (direction_unit θ ψ)).const_mul u

theorem reflected_action_limit(u a θ ψ β γ:ℝ)(U:0 < u):
    Tendsto (fun t=>u*renorm (direction θ ψ) (mirror (sourcePosition u a β γ)) t) (𝓝[>] (0:ℝ))
      (𝓝 (u*a*cos θ-scalarShift θ ψ β γ)):=by
  have E:= (renorm_limit (direction θ ψ) (mirror (sourcePosition u a β γ)) (direction_unit θ ψ)).const_mul u
  rw [mul_neg,reflected_exponent u a θ ψ β γ U.ne'] at E
  convert E using 1 <;>ring

def blockMatrix(u a θ ψ β γ α:ℝ):ℂ:=
    (a^2:ℂ)*(Real.exp (scalarShift θ ψ β γ):ℂ)*holonomy α*(planarL (u*a*cos θ):ℂ)

theorem holonomy_unit(α:ℝ):‖holonomy α‖=1:=by
  unfold holonomy
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem block_norm(u a θ ψ β γ α:ℝ)(A:0 < a):
    ‖blockMatrix u a θ ψ β γ α‖=a^2*Real.exp (scalarShift θ ψ β γ)*planarL (u*a*cos θ):=by
  unfold blockMatrix
  simp only [norm_mul,holonomy_unit,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),abs_of_pos (planarL_pos _),abs_of_pos A,abs_of_pos (sq_pos_of_pos A)]

theorem planar_block_log(a θ ψ β γ α:ℝ)(A:0 < a)(C:0 < cos θ):
    Tendsto (fun u:ℝ=>Real.log ‖blockMatrix u a θ ψ β γ α‖/u) atTop (𝓝 (a*cos θ)):=by
  have V:0<a*cos θ:=mul_pos A C
  have E:Tendsto (fun u:ℝ=>u*a*cos θ) atTop atTop:=by
    rw [show (fun u:ℝ=>u*a*cos θ)=(fun u=> (a*cos θ)*u) by funext u;ring]
    exact tendsto_id.const_mul_atTop V
  have F:= (AdS5CFT4.Localization.SusyRenyiWilson.circle_log_leading.comp E).const_mul (a*cos θ)
  have G:Tendsto (fun u:ℝ=>(Real.log (a^2)+scalarShift θ ψ β γ)/u) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_id
  simp only [mul_one] at F
  have T:=F.add G
  rw [add_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u U
  rw [block_norm _ _ _ _ _ _ _ A,Real.log_mul (by positivity) (planarL_pos _).ne',
    Real.log_mul (by positivity) (exp_ne_zero _),log_exp]
  change (a*cos θ)*(Real.log (planarL (u*a*cos θ))/(u*a*cos θ))+
    (Real.log (a^2)+scalarShift θ ψ β γ)/u=_
  field_simp [U.ne',A.ne',C.ne'] <;> ring


theorem geometric_log(a θ ψ β γ:ℝ):
    Tendsto (fun u:ℝ=>exponent u a θ ψ β γ/u) atTop (𝓝 (a*cos θ)):=by
  have H:Tendsto (fun u:ℝ=>scalarShift θ ψ β γ/u) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_id
  have T: Tendsto (fun u:ℝ=> a*cos θ + scalarShift θ ψ β γ/u) atTop (𝓝 (a*cos θ)):=by
    simpa only [add_zero] using (tendsto_const_nhds (x:= a*cos θ)).add H
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u U
  unfold exponent;field_simp [U.ne'] <;> ring

theorem matched_leading(a θ ψ β γ α:ℝ)(A:0 < a)(C:0 < cos θ):
    Tendsto (fun u:ℝ=>Real.log ‖blockMatrix u a θ ψ β γ α‖/u-
      exponent u a θ ψ β γ/u) atTop (𝓝 0):=by
  simpa using (planar_block_log a θ ψ β γ α A C).sub (geometric_log a θ ψ β γ)

#print axioms geometric_exponent
#print axioms original_action_limit
#print axioms reflected_action_limit
#print axioms matched_leading
end AdS5CFT4.Localization.SurfaceBubbleString
