import AdS5CFT4.Gauge.BosonStarVariational
import AdS5CFT4.Gauge.BosonStarCubic
/-! Independent amplitude-squared jets of the exact rotating radial
Euler coefficient, using s=ε². The common factor ε is canceled, and
the analytic extension in s is used only near 0. This checks that
the previous polynomial solution includes the *true* disk quartic
rather than a free minimally coupled complex scalar only. -/
noncomputable section
namespace AdS5CFT4.Gauge.BosonStar
open Real

def Fs(r s:ℝ):ℝ:=F0 r+s*f2 r
def ds(r s:ℝ):ℝ:=s*d2 r
def rs(r s:ℝ):ℝ:=ground r+s*h3 r
def ps(r s:ℝ):ℝ:=ground1 r+s*h31 r
def ws(ω s:ℝ):ℝ:=4+s*ω
def D(r s:ℝ):ℝ:=1-s*(rs r s)^2/4

def kseries(r s:ℝ):ℝ:=1/D r s^2
def aa(r s:ℝ):ℝ:=exp (-ds r s)*Fs r s*kseries r s
def bb(r s:ℝ):ℝ:=exp (ds r s)/Fs r s*kseries r s

theorem D_jet(r:ℝ):HasDerivAt (D r) (-(ground r)^2/4) 0:=by
  have T:=hasDerivAt_id' (0:ℝ)
  have F:HasDerivAt (rs r) (h3 r) 0:=by
    convert (T.mul_const (h3 r)).const_add (ground r) using 1 <;>first | rfl | ring
  have P:=((T.mul (F.pow 2)).div_const 4).const_sub 1
  convert P using 1
  · rfl
  · norm_num [rs];ring

theorem kseries_jet(r:ℝ):HasDerivAt (kseries r) ((ground r)^2/2) 0:=by
  have T: D r 0=1:=by simp [D]
  convert (hasDerivAt_const (0:ℝ) (1:ℝ)).div ((D_jet r).pow 2)
    (by simp only [Pi.pow_apply,T];norm_num) using 1
  · rfl
  · simp [T,Pi.pow_apply];ring

theorem actual_flux_coefficient(r:ℝ):HasDerivAt (aa r) (A r) 0:=by
  have X:=hasDerivAt_id' (0:ℝ)
  have F:HasDerivAt (Fs r) (f2 r) 0:=by convert (X.mul_const (f2 r)).const_add (F0 r) using 1 <;>first | rfl | ring
  have Z:HasDerivAt (ds r) (d2 r) 0:=by convert X.mul_const (d2 r) using 1 <;>first | rfl | ring
  have J:=((Z.neg.exp).mul F).mul (kseries_jet r)
  convert J using 1
  · rfl
  · unfold kseries ds Fs D;norm_num [Pi.neg_apply,Pi.mul_apply]
    rw [(exact_metric_weight_coefficients r).1];ring

theorem actual_temporal_coefficient(r:ℝ):HasDerivAt (bb r) (B r) 0:=by
  have X:=hasDerivAt_id' (0:ℝ)
  have F:HasDerivAt (Fs r) (f2 r) 0:=by convert (X.mul_const (f2 r)).const_add (F0 r) using 1 <;>first | rfl | ring
  have Z:HasDerivAt (ds r) (d2 r) 0:=by convert X.mul_const (d2 r) using 1 <;>first | rfl | ring
  have J:=((Z.exp.div F (by simp [Fs,(F0_pos r).ne'])).mul (kseries_jet r))
  convert J using 1
  · rfl
  · unfold kseries ds Fs D;norm_num [Pi.div_apply,Pi.mul_apply]
    rw [(exact_metric_weight_coefficients r).2];field_simp [(F0_pos r).ne'] <;>ring

def radialFluxSeries(r s:ℝ):ℝ:=r^3*aa r s*ps r s
def timeSeries(r ω s:ℝ):ℝ:=r^3*(ws ω s)^2*bb r s*rs r s
def connectionSeries(r ω s:ℝ):ℝ:=
    -s*r^3*exp (-ds r s)/2*rs r s/(D r s)^3*
       (Fs r s*(ps r s)^2-exp (2*ds r s)*(ws ω s)^2*(rs r s)^2/Fs r s)

theorem actual_flux_amplitude_jet(r:ℝ):HasDerivAt (radialFluxSeries r) (flux3 r) 0:=by
  have P:HasDerivAt (ps r) (h31 r) 0:=by
    convert ((hasDerivAt_id' (0:ℝ)).mul_const (h31 r)).const_add (ground1 r) using 1 <;>first | rfl | ring
  have J:=((actual_flux_coefficient r).const_mul (r^3)).mul P
  convert J using 1
  · rfl
  · simp [flux3,aa,Fs,ds,kseries,D,ps];ring

theorem actual_time_amplitude_jet(r ω:ℝ):HasDerivAt (timeSeries r ω)
    (r^3*(16/F0 r*h3 r+16*B r*ground r+8*ω/F0 r*ground r)) 0:=by
  have X:=hasDerivAt_id' (0:ℝ)
  have W:HasDerivAt (ws ω) ω 0:=by convert (X.mul_const ω).const_add 4 using 1 <;>first | rfl | ring
  have P:HasDerivAt (rs r) (h3 r) 0:=by
    convert (X.mul_const (h3 r)).const_add (ground r) using 1 <;>first | rfl | ring
  have J:=((((W.pow 2).const_mul (r^3)).mul (actual_temporal_coefficient r)).mul P)
  convert J using 1
  · rfl
  · simp [ws,bb,ds,Fs,kseries,D,rs,Pi.pow_apply,Pi.mul_apply];ring
/-- The remaining nonlinear disk connection coefficient contains an
explicit s. Its derivative is its continuous multiplier at 0. -/
theorem actual_connection_amplitude_jet(r ω:ℝ):HasDerivAt (connectionSeries r ω)
    (-r^3*ground r*(F0 r*(ground1 r)^2-16*(ground r)^2/F0 r)/2) 0:=by
  let Q:=fun s:ℝ=> -r^3*exp (-ds r s)/2*rs r s/(D r s)^3*
       (Fs r s*(ps r s)^2-exp (2*ds r s)*(ws ω s)^2*(rs r s)^2/Fs r s)
  have C:DifferentiableAt ℝ Q 0:=by
    unfold Q ds D rs Fs ps ws
    fun_prop (disch:=first | simp [F0_pos,(F0_pos r).ne'] | positivity)
  have J:HasDerivAt Q (deriv Q 0) 0:=C.hasDerivAt
  convert (hasDerivAt_id' (0:ℝ)).mul J using 1
  · funext s;unfold connectionSeries Q;simp only [Pi.mul_apply];ring
  · simp [Q,ds,rs,D,Fs,ps,ws];ring

#print axioms actual_flux_amplitude_jet
#print axioms actual_time_amplitude_jet
#print axioms actual_connection_amplitude_jet
end AdS5CFT4.Gauge.BosonStar
