import AdS5CFT4.Gauge.STULongAxionFourier
/-! Actual Fourier variation of the dynamical breathing and two
Cartan log scalars around an arbitrary radial background. Radial
gauge fixes h_{ra}=0; metric trace enters through its true
derivative, not through a fitted susceptibility. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set
open scoped Topology
def scalarJt(M:Base)(P:Pert)(ε:ℝ):ℝ:=
  M.ρ*volRatio M P ε*(invTT M P ε*(ε*P.dt)+invTZ M P ε*(ε*P.dz))
def scalarJz(M:Base)(P:Pert)(ε:ℝ):ℝ:=
  M.ρ*volRatio M P ε*(invTZ M P ε*(ε*P.dt)+invZZ M P ε*(ε*P.dz))
def scalarJr(M:Base)(P:Pert)(b ε:ℝ):ℝ:=
  M.ρ*volRatio M P ε*(b+ε*P.dr)/M.D
theorem scalarJt_jet(M:Base)(P:Pert):
    HasDerivAt (scalarJt M P) (-M.ρ*P.dt/M.A) 0:=by
  unfold scalarJt
  have A:HasDerivAt (fun ε:ℝ=>ε*P.dt) P.dt 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const _
  have Z:HasDerivAt (fun ε:ℝ=>ε*P.dz) P.dz 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const _
  apply (((vol_jet M P).const_mul M.ρ).mul (((invTT_jet M P).mul A).add ((invTZ_jet M P).mul Z))).congr_deriv
  simp [volRatio,ratio_zero,invTT,invTZ];ring
theorem scalarJz_jet(M:Base)(P:Pert):
    HasDerivAt (scalarJz M P) (M.ρ*P.dz/M.C) 0:=by
  unfold scalarJz
  have A:HasDerivAt (fun ε:ℝ=>ε*P.dt) P.dt 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const _
  have Z:HasDerivAt (fun ε:ℝ=>ε*P.dz) P.dz 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const _
  apply (((vol_jet M P).const_mul M.ρ).mul (((invTZ_jet M P).mul A).add ((invZZ_jet M P).mul Z))).congr_deriv
  simp [volRatio,ratio_zero,invTZ,invZZ];ring
theorem scalarJr_jet(M:Base)(P:Pert)(b:ℝ):
    HasDerivAt (scalarJr M P b) (M.ρ/M.D*(P.dr+(P.tt+P.zz)/2*b)) 0:=by
  unfold scalarJr
  have E:=((hasDerivAt_id' (0:ℝ)).mul_const P.dr).const_add b
  apply ((((vol_jet M P).const_mul M.ρ).mul E).div_const M.D).congr_deriv
  simp [volRatio,ratio_zero];ring
structure ScalarProfile where
  M : ℝ→Base
  b : ℝ→ℝ
  ψ : ℝ→ℂ
  ψD : ℝ→ℂ
  tt : ℝ→ℂ
  zz : ℝ→ℂ
  s : ℂ
  k : ℂ
def ker(P:ScalarProfile)(r:ℝ):ℂ:=((P.M r).ρ:ℂ)/((P.M r).D:ℂ)
def tr(P:ScalarProfile)(r:ℝ):ℂ:=(P.tt r+P.zz r)/2
def bgFlux(P:ScalarProfile)(r:ℝ):ℂ:=ker P r*(P.b r:ℂ)
def Jr0(P:ScalarProfile)(r:ℝ):ℂ:=ker P r*(P.ψD r+tr P r*(P.b r:ℂ))
def Jt0(P:ScalarProfile)(r:ℝ):ℂ:= -((P.M r).ρ:ℂ)*P.s*P.ψ r/((P.M r).A:ℂ)
def Jz0(P:ScalarProfile)(r:ℝ):ℂ:=((P.M r).ρ:ℂ)*Complex.I*P.k*P.ψ r/((P.M r).C:ℂ)
def variedLap(P:ScalarProfile)(r:ℝ):ℂ:=
  (deriv (Jr0 P) r+P.s*Jt0 P r+Complex.I*P.k*Jz0 P r-tr P r*deriv (bgFlux P) r)/((P.M r).ρ:ℂ)
def reducedLap(P:ScalarProfile)(r:ℝ):ℂ:=
  deriv (fun r=>ker P r*P.ψD r) r/((P.M r).ρ:ℂ)-
    (P.s^2/((P.M r).A:ℂ)+P.k^2/((P.M r).C:ℂ))*P.ψ r+
    (P.b r:ℂ)*deriv (tr P) r/((P.M r).D:ℂ)
theorem actual_scalar_radial(P:ScalarProfile)(r:ℝ)
    (K:DifferentiableAt ℝ (fun r=>ker P r*P.ψD r) r)
    (T:DifferentiableAt ℝ (tr P) r)(B:DifferentiableAt ℝ (bgFlux P) r):
    variedLap P r=reducedLap P r:=by
  have E: Jr0 P = (fun r=>ker P r*P.ψD r)+tr P*bgFlux P:=by
    funext t;unfold Jr0 bgFlux;simp only [Pi.mul_apply,Pi.add_apply];ring
  have W:P.s*Jt0 P r+Complex.I*P.k*Jz0 P r= -((P.M r).ρ:ℂ)*(P.s^2/((P.M r).A:ℂ)+P.k^2/((P.M r).C:ℂ))*P.ψ r:=by
    unfold Jt0 Jz0
    linear_combination (((P.M r).ρ:ℂ)*P.k^2*P.ψ r/((P.M r).C:ℂ))*Complex.I_sq
  unfold variedLap reducedLap
  rw [E,(K.hasDerivAt.add (T.hasDerivAt.mul B.hasDerivAt)).deriv]
  calc
    _=(deriv (fun r=>ker P r*P.ψD r) r+deriv (tr P) r*bgFlux P r+(P.s*Jt0 P r+Complex.I*P.k*Jz0 P r))/((P.M r).ρ:ℂ):=by ring
    _=_:=by
      rw [W]
      unfold bgFlux ker
  -- exact cancellation of trace times background divergence
      field_simp [Complex.ofReal_ne_zero.mpr (P.M r).ρpos.ne',Complex.ofReal_ne_zero.mpr (P.M r).Dpos.ne'] <;>ring
#print axioms scalarJr_jet
#print axioms actual_scalar_radial
end AdS5CFT4.Gauge.STULongDual
