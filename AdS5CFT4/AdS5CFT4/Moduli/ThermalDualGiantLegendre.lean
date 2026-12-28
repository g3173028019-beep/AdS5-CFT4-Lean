import AdS5CFT4.Moduli.ThermalDualGiantGeometry
/-! Actual fixed internal angular charge of the thermal dual
giant with arbitrary radial velocity. At rest the measured
canonical energy differs from the zero-temperature BPS formula
by the exterior black lapse and the horizon-regular RR gauge. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalDualGiant
open Real
open GlobalBlackNull
open AdS5CFT4.Protected.D3

def charge(μ y dy ν:ℝ):ℝ:=momentum (volume y) (clock μ y dy) 1 0 ν
def internalMass(y p:ℝ):ℝ:=sqrt (y^3+p^2)
def velocity(μ y dy p:ℝ):ℝ:=sqrt (clock μ y dy)*p/internalMass y p
def fixedR(μ y yh dy p:ℝ):ℝ:=sqrt (clock μ y dy)*internalMass y p-rr y yh
def energyStatic(μ y yh p:ℝ):ℝ:=sqrt (lapse μ y*(y^3+p^2))-rr y yh

theorem actual_charge_jet{μ y yh dy ν:ℝ}(Q:0 < q μ y dy ν):
    HasDerivAt (lag μ y yh dy) (charge μ y dy ν) ν:=by
  apply canonical
  simpa [q] using Q

theorem actual_velocity{μ y dy:ℝ}(yp:0 < y)(Ap:0 < clock μ y dy)(p:ℝ):
    0 < q μ y dy (velocity μ y dy p) ∧ charge μ y dy (velocity μ y dy p)=p:=by
  have M:0 < volume y:=by unfold volume;positivity
  have H:0 < internalMass y p:=by unfold internalMass;positivity
  have H2:internalMass y p^2=y^3+p^2:=sq_sqrt (by positivity)
  have Q:q μ y dy (velocity μ y dy p)=clock μ y dy*(volume y)^2/(internalMass y p)^2:=by
    unfold q velocity
    rw [div_pow,mul_pow,sq_sqrt Ap.le,H2,volume_sq yp.le]
    field_simp [show y^3+p^2≠0 by positivity] <;>ring
  constructor
  · rw [Q];positivity
  · unfold charge momentum
    simp only [one_mul,add_zero]
    rw [show clock μ y dy-velocity μ y dy p^2=q μ y dy (velocity μ y dy p) by rfl,Q,
      sqrt_div (by positivity),sqrt_mul Ap.le,sqrt_sq M.le,sqrt_sq H.le]
    unfold velocity
    field_simp [H.ne',M.ne',(sqrt_pos.mpr Ap).ne'] <;>ring

theorem actual_legendre{μ y yh dy ν:ℝ}(yp:0 < y)(Ap:0 < clock μ y dy)(Q:0 < q μ y dy ν):
    ν*charge μ y dy ν-lag μ y yh dy ν=fixedR μ y yh dy (charge μ y dy ν):=by
  have A:0 < clock μ y dy-1*ν^2:=by simpa [q] using Q
  have H:=mass_shell (volume y) (clock μ y dy) 1 0 (rr y yh) ν one_ne_zero A
  have E:=energy_velocity (volume y) (clock μ y dy) 1 0 (rr y yh) ν A
  simp only [sub_zero,div_one,volume_sq yp.le] at H
  have pos:0≤energy (volume y) (clock μ y dy) 1 0 (rr y yh) ν+rr y yh:=by
    rw [E];unfold volume;positivity
  have S:=congrArg sqrt H
  rw [sqrt_sq pos,sqrt_mul Ap.le] at S
  change energy (volume y) (clock μ y dy) 1 0 (rr y yh) ν+rr y yh=
    sqrt (clock μ y dy)*internalMass y (charge μ y dy ν) at S
  unfold energy fixedR charge lag at *
  linarith

theorem actual_fixed_charge{μ y yh dy:ℝ}(yp:0 < y)(Ap:0 < clock μ y dy)(p:ℝ):
    let ν:=velocity μ y dy p
    HasDerivAt (lag μ y yh dy) p ν ∧ ν*p-lag μ y yh dy ν=fixedR μ y yh dy p:=by
  obtain ⟨Q,H⟩:=actual_velocity yp Ap p
  dsimp only
  exact ⟨by simpa [H] using actual_charge_jet (yh:=yh) Q,by simpa [H] using actual_legendre (yh:=yh) yp Ap Q⟩

theorem true_static_energy{μ y yh p:ℝ}(Fp:0 < lapse μ y):
    fixedR μ y yh 0 p=energyStatic μ y yh p:=by
  unfold fixedR clock energyStatic internalMass
  simp only [zero_pow (by decide:2≠0),zero_div,sub_zero]
  rw [sqrt_mul Fp.le]

#print axioms actual_charge_jet
#print axioms actual_fixed_charge
#print axioms true_static_energy
end AdS5CFT4.Moduli.ThermalDualGiant
