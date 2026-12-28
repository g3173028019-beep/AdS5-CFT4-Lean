import AdS5CFT4.Gauge.AxionPlasmaGeometry
/-! Unshifted physical theta source versus the normalized bulk
axion. Primary source MT arXiv:1106.1637v2 eqs.49--55:
theta=2π C0, χ=g_s C0, a=g_s n_D7, λ=4π g_s N.
This factor matters when quoting a high-temperature answer.
The classical source normalization is distinct from deriving
the full nonperturbative gauge theory in a theta background. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real
def thetaSource(n z:ℝ):ℝ:=2*Real.pi*n*z
def normalizedAxion(gs n z:ℝ):ℝ:=gs*n*z
def shiftedDilaton(gs varphi:ℝ):ℝ:=varphi-log gs
theorem exact_theta_gradient(gs n z:ℝ):
    HasDerivAt (thetaSource n) (2*Real.pi*n) z ∧ HasDerivAt (normalizedAxion gs n) (gs*n) z:=by
  constructor
  · unfold thetaSource;simpa using (hasDerivAt_id' z).const_mul (2*Real.pi*n)
  · unfold normalizedAxion;simpa using (hasDerivAt_id' z).const_mul (gs*n)
theorem kinetic_invariant {gs:ℝ}(gp:0<gs)(ϕ n:ℝ):
    exp (2*shiftedDilaton gs ϕ)*(gs*n)^2=exp (2*ϕ)*n^2:=by
  unfold shiftedDilaton
  rw [show 2*(ϕ-log gs)=2*ϕ-2*log gs by ring,exp_sub,mul_pow,show 2*log gs=log gs+log gs by ring,
    exp_add,exp_log gp]
  field_simp [gp.ne']
theorem normalized_boundary(gs:ℝ):shiftedDilaton gs (log gs)=0:=by simp [shiftedDilaton]
theorem physical_strength {gs N:ℝ}(gp:0<gs)(np:0<N)(n:ℝ):
    gs*n=(4*Real.pi*gs*N)/(4*Real.pi)*n/N ∧
    2*Real.pi*n=2*Real.pi*(gs*n)/gs:=by
  constructor <;>field_simp [gp.ne',np.ne',Real.pi_ne_zero] <;>ring
#print axioms exact_theta_gradient
#print axioms kinetic_invariant
#print axioms physical_strength
end AdS5CFT4.Gauge.AxionPlasma
