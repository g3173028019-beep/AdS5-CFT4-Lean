import AdS5CFT4.Gauge.TensorMomentumAction
import AdS5CFT4.Gauge.TensorMomentumRealResponse
/-! Original action normalization and physical Fourier momentum units.
The EF-to-static derivative shift is made in the true quadratic
Einstein-Hilbert density, so the finite-k spectral prefactor is
fixed independently of the optical scattering response. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Gauge.HotShear (area)
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
theorem static_action_Z (G:ℝ) (P:JetZ) (hL:0<P.L) (hr:0<P.r) (f:0<P.F) (D:ℝ):
    densityZ G {P with r1:=D-P.v1/P.F}=
      -area P.L P.r/(32*π*G)*(P.F*D^2-P.v1^2/P.F+(P.L/P.r)^2*P.z1^2):=by
  rw [action_exact (G:=G) {P with r1:=D-P.v1/P.F} (by exact hL) (by exact hr)]
  dsimp only
  field_simp [f.ne'] <;>ring
def lorentzDensityK (L H Ω K r D A:ℝ):ℝ:=
  (r/L)^3*(lapse L H r*D^2-Ω^2/lapse L H r*A^2+(L/r)^2*K^2*A^2)
theorem original_units_K {L H Ω K s:ℝ} (hl:0<L) (hh:0<H) (hs:s∈exterior) (A D:ℝ):
    H/s^2*lorentzDensityK L H Ω K (H/s) (-(s^2/H)*D) A=
      H^4/L^5*(black s/s^3*D^2-(Ω*L^2/H)^2/(black s*s^3)*A^2+(K*L^2/H)^2/s^3*A^2):=by
  have E:=original_units (Ω:=Ω) hl hh hs A D
  have f:0<black s:=bpos ⟨hs.1.le,hs.2⟩
  unfold lorentzDensityK lorentzDensity at *
  calc _=H/s^2*((H/s)/L)^3*(lapse L H (H/s)*(-(s^2/H)*D)^2-Ω^2/lapse L H (H/s)*A^2)+
       H/s^2*((H/s)/L)^3*(L/(H/s))^2*K^2*A^2:=by ring
    _=_:=by
      have G: H/s^2*((H/s)/L)^3*(L/(H/s))^2*K^2*A^2=H^4/L^5*((K*L^2/H)^2/s^3*A^2):=by
        field_simp [hl.ne',hh.ne',hs.1.ne'] <;>ring
      rw [G]
      linear_combination E
theorem spectral_momentum_units {L H G:ℝ} (hl:0<L) (hh:0<H) (g:0<G) {s:ℝ} (hs:s∈exterior) (Ω K A D:ℝ):
    deriv (fun d=>H/s^2*lorentzDensityK L H Ω K (H/s) (-(s^2/H)*d) A/(32*π*G)) D=
      spectralPrefactor L H G*(black s/s^3*D):=by
  have eq:(fun d=>H/s^2*lorentzDensityK L H Ω K (H/s) (-(s^2/H)*d) A/(32*π*G))=
    fun d=>H^4/L^5*(black s/s^3*d^2-(Ω*L^2/H)^2/(black s*s^3)*A^2+(K*L^2/H)^2/s^3*A^2)/(32*π*G):=by
    funext d;rw [original_units_K hl hh hs]
  rw [eq]
  have D0:=((((((hasDerivAt_pow 2 D).const_mul (black s/s^3)).sub_const ((Ω*L^2/H)^2/(black s*s^3)*A^2)).add_const ((K*L^2/H)^2/s^3*A^2)).const_mul (H^4/L^5)).div_const (32*π*G)).deriv
  rw [D0];unfold spectralPrefactor;ring
#print axioms static_action_Z
#print axioms original_units_K
#print axioms spectral_momentum_units
end AdS5CFT4.Gauge.TensorMomentum

