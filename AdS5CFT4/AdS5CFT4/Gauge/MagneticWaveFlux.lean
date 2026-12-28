import AdS5CFT4.Gauge.MagneticWaveRadial
/-! # Conserved absorptive flux of the constructed magnetic shear mode
For s=−iω, the ingoing Fourier phase has unit modulus. Its contribution
to the canonical (non-EF) momentum is the sKf term already in sP.
The flux is computed at the actual horizon and then propagated through
the entire exterior before any zero-frequency or ultraviolet limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.Compact
open MagneticHot ShearVolterra Complex Set Filter
open scoped Topology Interval ComplexConjugate
def freq (ω:ℝ):ℂ:=-Complex.I*(ω:ℂ)
def current (C:Coeff) (ω x:ℝ):=(conj (mode C (freq ω) x)*(freq ω*mom C (freq ω) x)).im
private theorem row {a κ ω:ℝ} {w f p:ℂ} (E:(a:ℂ)*w=freq ω*((κ:ℂ)*f-p)):
    (conj w*(freq ω*p)+conj f*(freq ω*(-((κ:ℂ)*w)))).im=0:=by
  have eq:freq ω*p=freq ω*(κ:ℂ)*f-(a:ℂ)*w:=by linear_combination E
  rw [eq];simp [freq,mul_im,mul_re];ring
private theorem cD {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) {ω x:ℝ}
    (small:Near (coeff bg H u c) (freq ω)) (hx:0<x) (xl:x<1):
    HasDerivAt (current (coeff bg H u c) ω) 0 x:=by
  let C:=coeff bg H u c;let s:=freq ω
  have d:=modeD C s x;have p:=momD C s hx xl.le;rw [weighted_eq bg H u c hx xl] at p
  have conjD:HasDerivAt (fun t=>conj (mode C s t)) (conj (wf C s x)) x:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x d
  have fluxD:=imCLM.hasFDerivAt.comp_hasDerivAt x (conjD.fun_mul (p.const_mul s))
  apply fluxD.congr_deriv
  apply row (a:=x*m.n (rho x)*k c m (rho x))
  simpa only [Complex.ofReal_mul] using constitutive bg H u c hx xl small
theorem flux_constant {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) {ω x:ℝ}
    (small:Near (coeff bg H u c) (freq ω)) (hx:0<x) (xl:x≤1):
    current (coeff bg H u c) ω x= -ω*k c m 0:=by
  let C:=coeff bg H u c;let s:=freq ω
  have all:∀t∈Icc x 1,ContinuousAt (current C ω) t:=by
    intro t ht
    exact Complex.continuous_im.continuousAt.comp ((continuous_conj.continuousAt.comp (modeD C s t).continuousAt).mul
      (continuousAt_const.mul (momD C s (hx.trans_le ht.1) ht.2).continuousAt))
  have eq:=constant_of_has_deriv_right_zero (a:=x) (b:=1) (f:=current C ω)
    (fun t h=>(all t h).continuousWithinAt) (fun t h=>(cD bg H u c small (hx.trans_le h.1) h.2).hasDerivWithinAt)
  rw [←eq 1 ⟨xl,le_rfl⟩,current,mode_hor,mom_hor]
  have e:C.M (1:unitInterval)=k c m 0:=(at_edge (mass_edge bg H u c)).2
  rw [e];simp [freq,mul_im,mul_re]
/-- For nonzero real frequency a radial node would have zero flux, contrary to
the nonzero true horizon area coupling. This does not assert absence of complex quasinormal poles. -/
theorem no_radial_node {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) {ω x:ℝ}
    (small:Near (coeff bg H u c) (freq ω)) (nn:ω≠0) (hx:0<x) (xl:x≤1):
    mode (coeff bg H u c) (freq ω) x≠0:=by
  intro h;have e:=flux_constant bg H u c small hx xl
  apply mul_ne_zero (neg_ne_zero.mpr nn) (kpos c H.positive.1 H.positive.2.1).ne'
  rw [←e,current,h];simp
#print axioms flux_constant
#print axioms no_radial_node
end AdS5CFT4.Gauge.MagneticShear.Compact
