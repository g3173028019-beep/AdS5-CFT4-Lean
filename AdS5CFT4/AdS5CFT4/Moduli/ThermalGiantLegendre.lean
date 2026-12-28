import AdS5CFT4.Moduli.ThermalGiantGeometry
/-! The actual fixed-R-charge Legendre transformation of the
thermal sphere giant wraps the same S³, but its point-particle
clock depends on the true external radial motion. At any
timelike external tangent the internal rest mass is independently
the already checked sphereH. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalGiant
open Real Set Filter
open scoped Topology
open GlobalBlackNull
open AdS5CFT4.Protected.D3

def pInternal(s A ν:ℝ):ℝ:=momentum (volume s) A (1-s) (s^2) ν
def vel(s A p:ℝ):ℝ:=sqrt A*(p-s^2)/((1-s)*sphereH s p)
def fixedR(μ y s dy dφ dθ p:ℝ):ℝ:=sqrt (clockA μ y dy dφ dθ)*sphereH s p

theorem actual_internal_momentum{μ y s dy dφ dθ ν:ℝ}
    (h:q μ y s dy dφ dθ ν>0):
    HasDerivAt (lag μ y s dy dφ dθ) (pInternal s (clockA μ y dy dφ dθ) ν) ν:=
  canonical _ _ _ _ _ _ h

theorem sphere_mass_identity{s:ℝ}(hs:0 < s)(h1:s<1)(p:ℝ):
    sphereH s p^2=(volume s)^2+(p-s^2)^2/(1-s):=by
  unfold sphereH
  rw [sq_sqrt (by positivity),volume_sq hs.le]
  field_simp [show 1-s≠0 by linarith] <;>ring

theorem sphere_mass_positive{s:ℝ}(hs:0 < s)(h1:s<1)(p:ℝ):0 < sphereH s p:=by
  have S:0 < sphereH s p^2:=by
    rw [sphere_mass_identity hs h1];unfold volume;positivity
  exact lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (sq_pos_iff.mp S))

theorem fixed_velocity_valid{s A:ℝ}(hs:0 < s)(h1:s<1)(Ap:0 < A)(p:ℝ):
    0 < A-(1-s)*vel s A p^2 ∧ pInternal s A (vel s A p)=p:=by
  have H:=sphere_mass_positive hs h1 p
  have M:0 < volume s:=by unfold volume;positivity
  have B:0 < 1-s:=sub_pos.mpr h1
  have D:A-(1-s)*vel s A p^2=A*(volume s)^2/(sphereH s p)^2:=by
    unfold vel
    rw [div_pow,mul_pow,sq_sqrt Ap.le]
    field_simp [H.ne',B.ne']
    rw [sphere_mass_identity hs h1]
    field_simp [B.ne'] <;>ring
  have Q:0 < A-(1-s)*vel s A p^2:=by rw [D];positivity
  constructor
  · exact Q
  · unfold pInternal momentum
    rw [D,sqrt_div (by positivity),sqrt_mul Ap.le,sqrt_sq M.le,sqrt_sq H.le]
    unfold vel
    field_simp [M.ne',H.ne',B.ne',(sqrt_pos.mpr Ap).ne'] <;>ring

theorem actual_thermal_legendre{μ y s dy dφ dθ ν:ℝ}(hs:0 < s)(h1:s<1)
    (Apos:0 < clockA μ y dy dφ dθ)(Qpos:0 < q μ y s dy dφ dθ ν):
    ν*pInternal s (clockA μ y dy dφ dθ) ν-lag μ y s dy dφ dθ ν=
      fixedR μ y s dy dφ dθ (pInternal s (clockA μ y dy dφ dθ) ν):=by
  let A:=clockA μ y dy dφ dθ
  let p:=pInternal s A ν
  have Q:0 < A-(1-s)*ν^2:=Qpos
  have B:0 < 1-s:=sub_pos.mpr h1
  have E:=mass_shell (volume s) A (1-s) (s^2) 0 ν B.ne' Q
  have V:=energy_velocity (volume s) A (1-s) (s^2) 0 ν Q
  simp only [add_zero] at E V
  have ep:0 ≤ energy (volume s) A (1-s) (s^2) 0 ν:=by
    rw [V];unfold volume;positivity
  have R:energy (volume s) A (1-s) (s^2) 0 ν=sqrt A*sphereH s p:=by
    have S:=congrArg sqrt E
    change sqrt ((energy (volume s) A (1-s) (s^2) 0 ν)^2)=
      sqrt (A*((volume s)^2+(p-s^2)^2/(1-s))) at S
    rw [sqrt_sq ep,←sphere_mass_identity hs h1 p,sqrt_mul Apos.le,sqrt_sq (sphere_mass_positive hs h1 p).le] at S
    exact S
  exact R

theorem actual_fixed_charge{μ y s dy dφ dθ:ℝ}(hs:0 < s)(h1:s<1)
    (Apos:0 < clockA μ y dy dφ dθ)(p:ℝ):
    let ν:=vel s (clockA μ y dy dφ dθ) p
    q μ y s dy dφ dθ ν>0 ∧ HasDerivAt (lag μ y s dy dφ dθ) p ν ∧
      ν*p-lag μ y s dy dφ dθ ν=fixedR μ y s dy dφ dθ p:=by
  dsimp only
  obtain ⟨Q,P⟩:=fixed_velocity_valid hs h1 Apos p
  have Q':0 < q μ y s dy dφ dθ (vel s (clockA μ y dy dφ dθ) p):=Q
  refine ⟨Q',?_,?_⟩
  · simpa [P] using actual_internal_momentum Q'
  · simpa [P] using actual_thermal_legendre hs h1 Apos Q'

theorem fixed_internal_minimum{μ y s dy dφ dθ p:ℝ}(hs:0 < s)(h1:s<1)(pp:0 < p)
    (Ap:0 < clockA μ y dy dφ dθ):
    sqrt (clockA μ y dy dφ dθ)*p ≤ fixedR μ y s dy dφ dθ p ∧
      (fixedR μ y s dy dφ dθ p=sqrt (clockA μ y dy dφ dθ)*p ↔ s=p):=by
  obtain ⟨L,E⟩:=sphere_bound hs h1 pp.le
  unfold fixedR
  refine ⟨mul_le_mul_of_nonneg_left L (sqrt_nonneg _),?_⟩
  constructor
  · intro H;exact (E.mp (mul_left_cancel₀ (sqrt_pos.mpr Ap).ne' H)).symm
  · intro H;rw [E.mpr H.symm]

#print axioms actual_internal_momentum
#print axioms actual_fixed_charge
#print axioms fixed_internal_minimum
end AdS5CFT4.Moduli.ThermalGiant
