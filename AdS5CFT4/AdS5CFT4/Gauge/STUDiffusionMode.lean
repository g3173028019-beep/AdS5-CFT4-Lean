import AdS5CFT4.Gauge.STUDiffusionOperator
/-! Genuine separated real long-wave mode of the selected projected
constitutive law, not a mode assumed to solve bulk equations.
The ordinary derivatives in the boundary conservation laws are
computed on physical (t,x) fields. Fixed-energy, fixed-pressure
sector with zero longitudinal energy velocity (conformal ε=3p).
The orthogonal projected charge evolution is a restricted model;
unprojected thermal/electric force balance is outside this leaf. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open AdS5CFT4.Moduli.STU Real
open scoped BigOperators

def envelope(D k t:ℝ):ℝ:=exp (-D*k^2*t)
def chargeMode(D k:ℝ)(u:Vec)(t z:ℝ):Vec:=fun i=>envelope D k t*cos (k*z)*u i
def betaMode(K s D k:ℝ)(x u:Vec)(t z:ℝ):Vec:=
    chargeSusceptibility K s x (chargeMode D k u t z)
def currentMode(K s T D k:ℝ)(x n σ u:Vec)(t z:ℝ):Vec:=
    fun i=>T*k*envelope D k t*sin (k*z)*mobility n σ (chargeSusceptibility K s x u) i

theorem project_scale(n E:Vec)(a:ℝ):project n (fun i=>a*E i)=fun i=>a*project n E i:=by
  funext i
  unfold project dot
  simp [Fin.sum_univ_three]
  ring
theorem mobility_scale(n σ E:Vec)(a:ℝ):mobility n σ (fun i=>a*E i)=fun i=>a*mobility n σ E i:=by
  unfold mobility
  rw [project_scale]
  have A:diagApply σ (fun i=>a*project n E i)=fun i=>a*diagApply σ (project n E) i:=by
    funext i;unfold diagApply;ring
  rw [A,project_scale]
theorem susceptibility_scale(K s a:ℝ)(x u:Vec):
    chargeSusceptibility K s x (fun i=>a*u i)=fun i=>a*chargeSusceptibility K s x u i:=by
  unfold chargeSusceptibility
  rw [betaResponse_scale]
  funext i
  ring
theorem actual_betaMode(K s D k:ℝ)(x u:Vec)(t z:ℝ):
    betaMode K s D k x u t z=fun i=>envelope D k t*cos (k*z)*chargeSusceptibility K s x u i:=by
  unfold betaMode chargeMode
  rw [susceptibility_scale]

theorem envelope_jet(D k t:ℝ):HasDerivAt (envelope D k) (-D*k^2*envelope D k t) t:=by
  exact (((hasDerivAt_id' t).const_mul (-D*k^2)).exp).congr_deriv (by simp [envelope];ring)
theorem cos_jet(k z:ℝ):HasDerivAt (fun z=>cos (k*z)) (-k*sin (k*z)) z:=by
  exact (((hasDerivAt_id' z).const_mul k).cos).congr_deriv (by ring)
theorem sin_jet(k z:ℝ):HasDerivAt (fun z=>sin (k*z)) (k*cos (k*z)) z:=by
  exact (((hasDerivAt_id' z).const_mul k).sin).congr_deriv (by ring)
theorem actual_chargeMode_t(D k:ℝ)(u:Vec)(t z:ℝ)(i:Fin 3):
    HasDerivAt (fun t=>chargeMode D k u t z i)
      (-D*k^2*envelope D k t*cos (k*z)*u i) t:=by
  unfold chargeMode
  exact (((envelope_jet D k t).mul_const (cos (k*z))).mul_const (u i)).congr_deriv (by ring)
theorem actual_betaMode_z(K s D k:ℝ)(x u:Vec)(t z:ℝ)(i:Fin 3):
    HasDerivAt (fun z=>betaMode K s D k x u t z i)
      (-k*envelope D k t*sin (k*z)*chargeSusceptibility K s x u i) z:=by
  simp_rw [actual_betaMode]
  exact (((cos_jet k z).const_mul (envelope D k t)).mul_const (chargeSusceptibility K s x u i)).congr_deriv (by ring)
theorem actual_currentMode_z(K s T D k:ℝ)(x n σ u:Vec)(t z:ℝ)(i:Fin 3):
    HasDerivAt (fun z=>currentMode K s T D k x n σ u t z i)
      (T*k^2*envelope D k t*cos (k*z)*mobility n σ (chargeSusceptibility K s x u) i) z:=by
  unfold currentMode
  exact (((sin_jet k z).const_mul (T*k*envelope D k t)).mul_const
    (mobility n σ (chargeSusceptibility K s x u) i)).congr_deriv (by ring)
theorem actual_mode_constitutive(K s T D k:ℝ)(x n σ u:Vec)(t z:ℝ):
    currentMode K s T D k x n σ u t z=fun i=> -T*mobility n σ
      (fun j=>deriv (fun z=>betaMode K s D k x u t z j) z) i:=by
  simp_rw [(actual_betaMode_z K s D k x u t z _).deriv]
  rw [mobility_scale]
  funext i
  unfold currentMode
  ring
theorem actual_mode_conservation(K s T D k:ℝ)(x n σ u:Vec)(t z:ℝ)
    (eig:diffusionOp K s T x n σ u=fun i=>D*u i)(i:Fin 3):
    deriv (fun t=>chargeMode D k u t z i) t+
      deriv (fun z=>currentMode K s T D k x n σ u t z i) z=0:=by
  rw [(actual_chargeMode_t D k u t z i).deriv,(actual_currentMode_z K s T D k x n σ u t z i).deriv]
  have E:=congrFun eig i
  unfold diffusionOp at E
  linear_combination k^2*envelope D k t*cos (k*z)*E
#print axioms actual_mode_constitutive
#print axioms actual_mode_conservation
end AdS5CFT4.Gauge.STUDC
