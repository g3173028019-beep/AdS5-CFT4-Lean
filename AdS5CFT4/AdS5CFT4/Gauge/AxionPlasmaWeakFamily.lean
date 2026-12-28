import AdS5CFT4.Gauge.AxionPlasmaWeak
import AdS5CFT4.Gauge.AxionPlasmaKubo
import Mathlib.Analysis.Calculus.TangentCone.Real
/-! Controlled first derivative in ε=a². At ε=0 the original
dilaton gradient vanishes, so metric-coefficient variations cancel
from the linearized scalar flux. A genuine mixed derivative
commutation input is stated for the parameter family. The
conditional viscosity slope follows from the uniquely derived
weak solution, not by defining the shear coefficient to match. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Set Filter
open scoped Topology
abbrev Family:=ℝ→ℝ→ℝ
def paramFlux(V R Φ:Family)(ε r:ℝ):ℝ:=V ε r*R ε r*deriv (Φ ε) r
def paramSource(V Z Φ:Family)(ε r:ℝ):ℝ:=V ε r*ε*exp (2*Φ ε r)*Z ε r
theorem actual_param_flux_jet (V R Φ:Family)(r:ℝ)(vD rD yD:ℝ)
    (Vj:HasDerivAt (fun ε=>V ε r) vD 0)(Rj:HasDerivAt (fun ε=>R ε r) rD 0)
    (Φj:HasDerivAt (fun ε=>deriv (Φ ε) r) yD 0)(zero:deriv (Φ 0) r=0):
    HasDerivAt (fun ε=>paramFlux V R Φ ε r) (V 0 r*R 0 r*yD) 0:=by
  apply ((Vj.fun_mul Rj).fun_mul Φj).congr_deriv
  rw [zero];ring
theorem actual_param_source_jet (V Z Φ:Family)(r:ℝ)(vD zD φD:ℝ)
    (Vj:HasDerivAt (fun ε=>V ε r) vD 0)(Zj:HasDerivAt (fun ε=>Z ε r) zD 0)
    (Φj:HasDerivAt (fun ε=>Φ ε r) φD 0)(zero:Φ 0 r=0):
    HasDerivAt (fun ε=>paramSource V Z Φ ε r) (V 0 r*Z 0 r) 0:=by
  apply (((Vj.fun_mul (hasDerivAt_id' (0:ℝ))).fun_mul ((Φj.const_mul 2).exp)).fun_mul Zj).congr_deriv
  rw [zero];norm_num
theorem actual_linearized_source {L H r:ℝ}(lp:0<L)(rp:0<r)(V Z Φ:Family)
    (vD zD φD:ℝ)(Vj:HasDerivAt (fun ε=>V ε r) vD 0)(Zj:HasDerivAt (fun ε=>Z ε r) zD 0)
    (Φj:HasDerivAt (fun ε=>Φ ε r) φD 0)(zero:Φ 0 r=0)
    (baseV:V 0 r=neutralVolume L r)(baseZ:Z 0 r=(L/r)^2):
    HasDerivAt (fun ε=>paramSource V Z Φ ε r) (weakSource L r) 0:=by
  apply (actual_param_source_jet V Z Φ r vD zD φD Vj Zj Φj zero).congr_deriv
  rw [baseV,baseZ]
  unfold neutralVolume weakSource
  field_simp [lp.ne',rp.ne']
theorem actual_linearized_ode {L H r:ℝ}(lp:0<L)(rp:H<r)(hp:0<H)(V R Z Φ:Family)(y:ℝ→ℝ)
    (vD zD φD:ℝ)(Vj:HasDerivAt (fun ε=>V ε r) vD 0)(Zj:HasDerivAt (fun ε=>Z ε r) zD 0)
    (Φj:HasDerivAt (fun ε=>Φ ε r) φD 0)(zero:Φ 0 r=0)
    (baseV:V 0 r=neutralVolume L r)(baseZ:Z 0 r=(L/r)^2)
    (mix:HasDerivWithinAt (fun ε=>deriv (paramFlux V R Φ ε) r) (deriv (neutralFlux L H y) r) (Ici 0) 0)
    (eq:∀ᶠ ε in 𝓝[≥] (0:ℝ),deriv (paramFlux V R Φ ε) r=paramSource V Z Φ ε r):
    deriv (neutralFlux L H y) r=weakSource L r:=by
  have S:HasDerivWithinAt (fun ε=>paramSource V Z Φ ε r) (weakSource L r) (Ici 0) 0:=
    (actual_linearized_source (H:=H) lp (hp.trans rp) V Z Φ vD zD φD Vj Zj Φj zero baseV baseZ).hasDerivWithinAt
  have S':HasDerivWithinAt (fun ε=>deriv (paramFlux V R Φ ε) r) (weakSource L r) (Ici 0) 0:=
    S.congr_of_eventuallyEq_of_mem eq (show (0:ℝ)∈Ici 0 by change (0:ℝ)≤0;exact le_rfl)
  rw [←mix.derivWithin (uniqueDiffWithinAt_Ici 0),S'.derivWithin (uniqueDiffWithinAt_Ici 0)]
theorem corrected_ratio_jet {L H:ℝ}(lp:0<L)(hp:0<H)(φH η:ℝ→ℝ)
    (D:HasDerivAt φH (weakPhi L H H) 0)(zero:φH 0=0)
    (Read:η=ᶠ[𝓝[≥] (0:ℝ)] (fun ε=>exp (φH ε)/(4*Real.pi))):
    HasDerivWithinAt η (-L^4*log 2/(16*Real.pi*H^2)) (Ici 0) 0:=by
  have P:HasDerivAt (fun ε=>exp (φH ε)/(4*Real.pi)) (-L^4*log 2/(16*Real.pi*H^2)) 0:=by
    apply (D.exp.div_const (4*Real.pi)).congr_deriv
    rw [zero,exp_zero,one_mul,weak_H_value L hp]
    ring
  exact P.hasDerivWithinAt.congr_of_eventuallyEq_of_mem Read (show (0:ℝ)∈Ici 0 by change (0:ℝ)≤0;exact le_rfl)
theorem fixed_temperature_coefficient {L H T:ℝ}(lp:0<L)(hp:0<H)(tp:0<T)(temp:T=H/(Real.pi*L^2))
    (φH η:ℝ→ℝ)(D:HasDerivAt φH (weakPhi L H H) 0)(zero:φH 0=0)
    (Read:η=ᶠ[𝓝[≥] (0:ℝ)] (fun ε=>exp (φH ε)/(4*Real.pi))):
    HasDerivWithinAt η (-log 2/(16*Real.pi^3*T^2)) (Ici 0) 0:=by
  have J:=corrected_ratio_jet lp hp φH η D zero Read
  apply J.congr_deriv
  rw [temp]
  field_simp [lp.ne',hp.ne',Real.pi_ne_zero]
#print axioms actual_param_flux_jet
#print axioms actual_linearized_ode
#print axioms fixed_temperature_coefficient
end AdS5CFT4.Gauge.AxionPlasma
