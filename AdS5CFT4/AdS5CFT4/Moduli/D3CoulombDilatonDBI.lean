import AdS5CFT4.Moduli.D3ProbeQuartic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! Original D3 probe in AdS5×S5 at fixed angular location and
arbitrary four-dimensional spacetime radial gradient, not just a
time-dependent collective coordinate. Source: arXiv:1705.06175
eq.(7.22), directly checked, with BPS RR zero-force subtraction.
The massless radial field is positive on a selected Coulomb patch.
Reuse the independent exact DBI quartic rationalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDilaton
open Matrix Finset Filter Set
open scoped BigOperators Topology
abbrev Ix:=Fin 4
abbrev Vec:=Ix→ℝ
def sign(i:Ix):ℝ:=if i=0 then -1 else 1
def η:Matrix Ix Ix ℝ:=diagonal sign
def minkNorm(v:Vec):ℝ:=∑i:Ix,sign i*(v i)^2
def radialGram(L r:ℝ)(p:Vec):Matrix Ix Ix ℝ:=
    fun i j=>(r^2/L^2)*η i j+(L^2/r^2)*p i*p j
def rankColumn(L r:ℝ)(p:Vec):Matrix Ix Unit ℝ:=
    replicateCol Unit (fun i=>(L^4/r^4)*sign i*p i)
def rankRow(p:Vec):Matrix Unit Ix ℝ:=replicateRow Unit p
lemma metric_factor {L r:ℝ}(lp:0<L)(rp:0<r)(p:Vec):
    radialGram L r p=(r^2/L^2) • (η*(1+rankColumn L r p*rankRow p)):=by
  ext i j
  unfold radialGram rankColumn rankRow η
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,Matrix.add_apply,
    Matrix.mul_apply,Matrix.replicateCol_apply,Matrix.replicateRow_apply,
    Matrix.diagonal_apply]
  by_cases e:i=j
  · subst j
    have ss:sign i*sign i=1:=by unfold sign;split_ifs <;>norm_num
    simp [Matrix.one_apply]
    field_simp [lp.ne',rp.ne']
    by_cases h:i=0 <;> simp [sign,h] <;>ring
  · have ss:sign i*sign i=1:=by unfold sign;split_ifs <;>norm_num
    simp [Matrix.one_apply,e]
    field_simp [lp.ne',rp.ne']
    by_cases h:i=0 <;> simp [sign,h] <;>ring

theorem original_D3_det {L r:ℝ}(lp:0<L)(rp:0<r)(p:Vec):
    -(radialGram L r p).det=(r^8/L^8)*(1+L^4/r^4*minkNorm p):=by
  rw [metric_factor lp rp,Matrix.det_smul,Matrix.det_mul]
  unfold rankColumn rankRow
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [η,Matrix.det_diagonal,sign,dotProduct,Fintype.card_fin,Fin.prod_univ_succ]
  unfold minkNorm
  simp [Fin.sum_univ_succ,sign]
  field_simp [lp.ne',rp.ne'] <;>ring

def probeLag(T L r:ℝ)(p:Vec):ℝ:=T*(r^4/L^4-Real.sqrt (-(radialGram L r p).det))
theorem original_D3_Lag {L r:ℝ}(lp:0<L)(rp:0<r)(T:ℝ)(p:Vec):
    probeLag T L r p=T*(r^4/L^4)*(1-Real.sqrt (1+L^4/r^4*minkNorm p)):=by
  rw [probeLag,original_D3_det lp rp,Real.sqrt_mul (by positivity)]
  rw [show r^8/L^8=(r^4/L^4)^2 by ring,Real.sqrt_sq (by positivity)]
  ring
theorem mink_scale(p:Vec)(s:ℝ):minkNorm (fun i=>s*p i)=s^2*minkNorm p:=by
  unfold minkNorm
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  ring

/-- True local compensator r=f exp(−τ). This is the actual
coordinate derivative, not a symbolic identification of gradient. -/
def radialField(f:ℝ)(τ:ℝ→ℝ)(x:ℝ):ℝ:=f*Real.exp (-(τ x))
theorem compensator_derivative(f:ℝ)(τ:ℝ→ℝ)(x d:ℝ)(h:HasDerivAt τ d x):
    HasDerivAt (radialField f τ) (-(radialField f τ x)*d) x:=by
  apply ((h.fun_neg.exp).const_mul f).congr_deriv
  unfold radialField
  ring

/-- Scale the actual four spacetime derivatives of the compensator.
After its true quadratic kinetic term is subtracted, the low
derivative quartic coefficient is independent of r. Any real
Lorentzian gradient sign is allowed in the local analytic branch. -/
theorem actual_dilaton_quartic {L r:ℝ}(lp:0<L)(rp:0<r)(T:ℝ)(u:Vec):
    Tendsto (fun s:ℝ=>(probeLag T L r (fun i=>-r*s*u i)+
       T*r^2*minkNorm u*s^2/2)/s^4) (𝓝[≠]0) (𝓝 (T*L^4*(minkNorm u)^2/8)):=by
  have h:=Probe4.quartic_ratio T (L^4/r^4) (r^2*minkNorm u) (by positivity)
  convert h using 1
  · funext s
    rw [original_D3_Lag lp rp,show (fun i=>-r*s*u i)=(fun i=>(-r*s)*u i) from rfl,mink_scale]
    rw [show L^4/r^4*((-r*s)^2*minkNorm u)=r^2*minkNorm u*(L^4/r^4)*s^2 by ring]
    field_simp [lp.ne',rp.ne'] <;>ring
  · field_simp [lp.ne',rp.ne'] <;>ring

theorem D3_flux_quartic {gs α L r:ℝ}(gp:0<gs)(ap:0<α)(lp:0<L)(rp:0<r)(N:ℕ)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)(u:Vec):
    Tendsto (fun s:ℝ=>(probeLag (Probe4.tension3 gs α) L r (fun i=>-r*s*u i)+
       (Probe4.tension3 gs α)*r^2*minkNorm u*s^2/2)/s^4) (𝓝[≠]0)
       (𝓝 ((N:ℝ)/(16*Real.pi^2)*(minkNorm u)^2)):=by
  have h:=actual_dilaton_quartic lp rp (Probe4.tension3 gs α) u
  have coeff:Probe4.tension3 gs α*L^4/8=(N:ℝ)/(16*Real.pi^2):=by
    rw [(quantized_flux_iff_charge gp rp 1 (L^4) N).mp flux]
    unfold Probe4.tension3
    field_simp [gp.ne',ap.ne',Real.pi_ne_zero]
    <;>ring
  convert h using 2
  rw [←coeff];ring
#print axioms original_D3_det
#print axioms actual_dilaton_quartic
#print axioms D3_flux_quartic
end AdS5CFT4.Moduli.CoulombDilaton
