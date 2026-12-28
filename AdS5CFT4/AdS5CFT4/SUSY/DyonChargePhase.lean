import AdS5CFT4.SUSY.DyonFields
import AdS5CFT4.SUSY.SchurPQChargePhase

/-! In the axion-zero, one negative magnetic unit convention of the
checked SU2 Julia–Zee solution, the flux ratio s/c=p/τ₂ fixes both
real coefficients in the actual gauge supersymmetry involution.
The identical complex unit phase is the one independently entering
the (p,q) string κ and DBI tension. This identifies the physical
charge-phase data; it does not assume a full D3/10d global Killing
spinor intertwiner or a nonperturbative dyon spectrum. -/
noncomputable section
open Matrix UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
namespace AdS5CFT4.SUSY.IIBSpin.Dyon
open AdS5CFT4.Moduli

def dyonPhase(s c:ℝ):ℂ:=(s:ℂ)+Complex.I*(c:ℂ)
lemma phase_re(s c:ℝ):(dyonPhase s c).re=s:=by simp [dyonPhase,Complex.mul_re]
lemma phase_im(s c:ℝ):(dyonPhase s c).im=c:=by simp [dyonPhase,Complex.mul_im]
lemma phase_norm(s c:ℝ)(u:s^2+c^2=1):‖dyonPhase s c‖=1:=by
 have H:Complex.normSq (dyonPhase s c)=1:=by
  rw [Complex.normSq_apply,phase_re,phase_im]
  simpa [pow_two] using u
 rw [Complex.normSq_eq_norm_sq] at H
 nlinarith [norm_nonneg (dyonPhase s c)]

theorem charge_period_read (p:ℤ)(τ:ℍ)(s c:ℝ)(cp:0<c)(hθ:τ.re=0)
 (ratio:s/c=(p:ℝ)/τ.im):
 chargePeriod p (-1) τ=(τ.im/c:ℝ) • dyonPhase s c:=by
 have eq:s*τ.im=(p:ℝ)*c:=(div_eq_div_iff cp.ne' τ.im_pos.ne').mp ratio
 apply Complex.ext
 · simp [chargePeriod,dyonPhase,Complex.mul_re,Complex.smul_re,hθ]
   field_simp [cp.ne']
   linarith
 · simp [chargePeriod,dyonPhase,Complex.mul_im,Complex.smul_im]
   field_simp [cp.ne']

theorem exactly_charge_phase (p:ℤ)(τ:ℍ)(s c:ℝ)(cp:0<c)(hθ:τ.re=0)
 (ratio:s/c=(p:ℝ)/τ.im)(u:s^2+c^2=1):
 chargePhase p (-1) τ=dyonPhase s c:=by
 have hscale:0<τ.im/c:=div_pos τ.im_pos cp
 unfold chargePhase unitPhase
 rw [charge_period_read p τ s c cp hθ ratio,norm_smul,Real.norm_eq_abs,abs_of_pos hscale,
   phase_norm s c u,mul_one]
 rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.ofReal_eq_complex_ofReal]
 have H:((τ.im/c:ℝ):ℂ)≠0:=by exact_mod_cast hscale.ne'
 rw [smul_eq_mul,mul_div_cancel_left₀ _ H]

theorem same_phase_projector (p:ℤ)(τ:ℍ)(s c:ℝ)(cp:0<c)(hθ:τ.re=0)
 (ratio:s/c=(p:ℝ)/τ.im)(u:s^2+c^2=1):
 dyonP s c=((chargePhase p (-1) τ).re:ℂ) • electricP+
             ((chargePhase p (-1) τ).im:ℂ) • magneticP:=by
 rw [exactly_charge_phase p τ s c cp hθ ratio u,phase_re,phase_im]
 rfl
/-- The actual quantized PS charge parameters, not a phase fitted
to the string result. Their normalized direction is the exact
charge phase used by the independently checked bulk κ. -/
theorem quantized_projector (p:ℤ)(τ:ℍ)(g2:ℝ)(gp:0<g2)
 (hθ:τ.re=0)(ht:τ.im=4*Real.pi/g2):
 dyonP (AdS5CFT4.Moduli.SU2Monopole.sCharge g2 p)
       (AdS5CFT4.Moduli.SU2Monopole.cCharge g2 p)=
 ((chargePhase p (-1) τ).re:ℂ) • electricP+
 ((chargePhase p (-1) τ).im:ℂ) • magneticP:=by
 let c:=AdS5CFT4.Moduli.SU2Monopole.cCharge g2 p
 let s:=AdS5CFT4.Moduli.SU2Monopole.sCharge g2 p
 have cp:0<c:=by unfold c AdS5CFT4.Moduli.SU2Monopole.cCharge;positivity
 have H:s/c=(p:ℝ)/τ.im:=by
  unfold s AdS5CFT4.Moduli.SU2Monopole.sCharge
  rw [ht]
  change (g2*(p:ℝ)/(4*Real.pi))*c/c=(p:ℝ)/(4*Real.pi/g2)
  field_simp [gp.ne',cp.ne',Real.pi_ne_zero]
 have u:s^2+c^2=1:=by
  change (AdS5CFT4.Moduli.SU2Monopole.sCharge g2 p)^2+
   (AdS5CFT4.Moduli.SU2Monopole.cCharge g2 p)^2=1
  rw [add_comm]
  exact AdS5CFT4.Moduli.SU2Monopole.charge_circle g2 p
 exact same_phase_projector p τ s c cp hθ H u
#print axioms quantized_projector
#print axioms exactly_charge_phase
#print axioms same_phase_projector
end AdS5CFT4.SUSY.IIBSpin.Dyon
