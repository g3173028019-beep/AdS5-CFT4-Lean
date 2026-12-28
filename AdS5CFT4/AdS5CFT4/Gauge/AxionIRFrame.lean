import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/-! Exact Lifshitz-like finite-temperature IR of the spatial
theta-gradient IIB/SYM plasma, proper radial coordinate ρ.
This is the selected scaling solution of the local 5d
Einstein-axion-dilaton system, not a UV-complete RG interpolation.
The relative normalization z/w=e^(−φ/2) is chosen consistently
with the independently checked normalized anisotropy flux. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionIR
open Real
def κ:ℝ:=sqrt (12/11)
def c:ℝ:=11*κ/6
theorem kpos:0<κ:=by unfold κ;positivity
theorem ksq:κ^2=12/11:=by unfold κ;rw [sq_sqrt (by norm_num)]
theorem cpos:0<c:=by unfold c;positivity [kpos]
def x(ρ:ℝ):ℝ:=sinh (c*ρ)/cosh (c*ρ)
def xd(ρ:ℝ):ℝ:=c*(1-x ρ^2)
theorem x_pos {ρ:ℝ}(hr:0<ρ):0<x ρ:=by
  unfold x
  exact div_pos (sinh_pos_iff.mpr (mul_pos cpos hr)) (cosh_pos _)
theorem x_jet(ρ:ℝ):HasDerivAt x (xd ρ) ρ:=by
  have D:= (hasDerivAt_id' ρ).const_mul c
  have T:=((hasDerivAt_sinh (c*ρ)).comp ρ D)
  have U:=((hasDerivAt_cosh (c*ρ)).comp ρ D)
  unfold xd x
  apply (T.div U (cosh_pos _).ne').congr_deriv
  simp only [Function.comp_apply,mul_one]
  field_simp [(cosh_pos (c*ρ)).ne'] <;>ring
def w(h ρ:ℝ):ℝ:=h*(cosh (c*ρ))^(6/11:ℝ)
def φ0(a:ℝ):ℝ:=log (8/(3*a^2))/3
def φ(a h ρ:ℝ):ℝ:=φ0 a+(2/3)*log (w h ρ)
def z(a h ρ:ℝ):ℝ:=w h ρ*exp (-(φ a h ρ)/2)
def n(h ρ:ℝ):ℝ:=w h ρ*x ρ
theorem w_pos {h:ℝ}(hh:0<h)(ρ:ℝ):0<w h ρ:=by unfold w;positivity [cosh_pos (c*ρ)]
theorem z_pos {h:ℝ}(hh:0<h)(a ρ:ℝ):0<z a h ρ:=by unfold z;positivity [w_pos hh ρ]
theorem n_pos {h ρ:ℝ}(hh:0<h)(hr:0<ρ):0<n h ρ:=by unfold n;exact mul_pos (w_pos hh _) (x_pos hr)
theorem w_jet(h ρ:ℝ):HasDerivAt (w h) (κ*x ρ*w h ρ) ρ:=by
  have D:= (hasDerivAt_id' ρ).const_mul c
  have U:=((hasDerivAt_cosh (c*ρ)).comp ρ D)
  have J:HasDerivAt (fun ρ=>cosh (c*ρ)^(6/11:ℝ)) (_:ℝ) ρ:=
    U.rpow_const (Or.inl (cosh_pos _).ne')
  unfold w x
  apply (J.const_mul h).congr_deriv
  have P:cosh (c*ρ)^(6/11-1:ℝ)=cosh (c*ρ)^(6/11:ℝ)/cosh (c*ρ):=by
    rw [rpow_sub (cosh_pos _),rpow_one]
  simp only [Function.comp_apply,mul_one]
  rw [P]
  unfold c
  ring
theorem φ_jet {h:ℝ}(hh:0<h)(a ρ:ℝ):
    HasDerivAt (φ a h) ((2/3)*κ*x ρ) ρ:=by
  unfold φ
  apply (((w_jet h ρ).log (w_pos hh ρ).ne').const_mul (2/3) |>.const_add (φ0 a)).congr_deriv
  field_simp [(w_pos hh ρ).ne'] <;>ring
theorem z_jet {h:ℝ}(hh:0<h)(a ρ:ℝ):
    HasDerivAt (z a h) ((2/3)*κ*x ρ*z a h ρ) ρ:=by
  unfold z
  apply ((w_jet h ρ).mul (((φ_jet hh a ρ).neg.div_const 2).exp)).congr_deriv
  simp only [Pi.neg_apply]
  ring
theorem n_jet(h ρ:ℝ):
    HasDerivAt (n h) ((κ-c)*x ρ*n h ρ+c*w h ρ) ρ:=by
  unfold n
  apply ((w_jet h ρ).mul (x_jet ρ)).congr_deriv
  unfold xd
  ring
theorem n_log_jet {h ρ:ℝ}(hh:0<h)(hr:0<ρ):
    HasDerivAt (n h) (((κ-c)*x ρ+c/x ρ)*n h ρ) ρ:=by
  apply (n_jet h ρ).congr_deriv
  unfold n
  field_simp [(x_pos hr).ne'] <;>ring
theorem actual_axion_const {a h:ℝ}(ha:a≠0)(hh:0<h)(ρ:ℝ):
    exp (2*φ a h ρ)*a^2/z a h ρ^2=8/3:=by
  have W:0<w h ρ:=w_pos hh ρ
  have C:exp (3*φ a h ρ)=(8/(3*a^2))*(w h ρ)^2:=by
    rw [show 3*φ a h ρ=log (8/(3*a^2))+2*log (w h ρ) by unfold φ φ0;ring,
      exp_add,exp_log (by positivity),show 2*log (w h ρ)=log (w h ρ)+log (w h ρ) by ring,
      exp_add,exp_log W]
    ring
  have Q:exp (-(φ a h ρ)/2)^2= exp (-(φ a h ρ)):=by rw [pow_two,←exp_add];congr 1;ring
  unfold z
  rw [mul_pow,Q,exp_neg]
  field_simp [W.ne',(exp_pos _).ne']
  have E:exp (2*φ a h ρ)*exp (φ a h ρ)=exp (3*φ a h ρ):=by rw [←exp_add];congr 1;ring
  rw [show exp (2*φ a h ρ)*a^2*exp (φ a h ρ)=a^2*(exp (2*φ a h ρ)*exp (φ a h ρ)) by ring,E,C]
  field_simp [ha] <;>ring
#print axioms x_jet
#print axioms φ_jet
#print axioms n_log_jet
#print axioms actual_axion_const
end AdS5CFT4.Gauge.AxionIR
