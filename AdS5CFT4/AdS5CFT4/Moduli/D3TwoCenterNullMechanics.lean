import AdS5CFT4.Moduli.D3TwoCenterNullGeometry
/-! Actual affine null-geodesic Noether momenta and reduction at
fixed time/azimuth momenta. Routhian and potential are deduced
from the previous Cartesian metric contraction. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter.NullOrbit
open Real

def energy(a C z s dt:ℝ):ℝ:=dt/sqrt (H a C z s)
def angular(a C z s dφ:ℝ):ℝ:=sqrt (H a C z s)*s^2*dφ
def inversePotential(a C z s:ℝ):ℝ:=H a C z s*s^2
def potential(a C z s:ℝ):ℝ:=(inversePotential a C z s)⁻¹

theorem potential_pos(a z:ℝ){C s:ℝ}(cp:0<C)(sp:0<s):0 < inversePotential a C z s:=
  mul_pos (H_pos a z cp sp) (sq_pos_of_pos sp)

theorem energy_momentum(a C z s dt dz ds dφ:ℝ):
    HasDerivAt (fun t=>lag a C z s t dz ds dφ) (-energy a C z s dt) dt:=by
  unfold lag energy
  apply (((((hasDerivAt_id' dt).pow 2).neg.div_const _).add_const _).div_const 2).congr_deriv
  ring

theorem angular_momentum(a C z s dt dz ds dφ:ℝ):
    HasDerivAt (fun t=>lag a C z s dt dz ds t) (angular a C z s dφ) dφ:=by
  unfold lag angular
  convert (((((((hasDerivAt_id' dφ).pow 2).const_mul (s^2)).const_add (dz^2+ds^2)).const_mul
    (sqrt (H a C z s))).const_add (-dt^2/sqrt (H a C z s))).div_const 2) using 1
  ring

theorem actual_null_constraint(a z dt dz ds dφ:ℝ){C s:ℝ}(cp:0<C)(sp:0<s)
    (hn:lag a C z s dt dz ds dφ=0):
    dz^2+ds^2=energy a C z s dt^2-angular a C z s dφ^2*potential a C z s:=by
  have hp:=H_pos a z cp sp
  have hp2:=sq_sqrt hp.le
  unfold lag at hn
  unfold energy angular potential inversePotential
  rw [div_pow,mul_pow,mul_pow,hp2]
  field_simp [hp.ne',sp.ne',(sqrt_pos.mpr hp).ne'] at hn ⊢
  rw [hp2] at hn
  linear_combination hn

/-- Independent fixed-momentum inverse of the actual velocity
Legendre map, valid for the regular circle s>0. -/
def td(a C z s E:ℝ):ℝ:=sqrt (H a C z s)*E
def φd(a C z s J:ℝ):ℝ:=J/(sqrt (H a C z s)*s^2)

theorem canonical_velocities(a z E J:ℝ){C s:ℝ}(cp:0<C)(sp:0<s):
    energy a C z s (td a C z s E)=E ∧
    angular a C z s (φd a C z s J)=J:=by
  have hp:0<sqrt (H a C z s):=sqrt_pos.mpr (H_pos a z cp sp)
  unfold energy td angular φd
  constructor <;>field_simp [hp.ne',sp.ne']

def routh(a C z s E J dz ds:ℝ):ℝ:=
    lag a C z s (td a C z s E) dz ds (φd a C z s J)+E*td a C z s E-J*φd a C z s J

theorem literal_routhian(a z E J dz ds:ℝ){C s:ℝ}(cp:0<C)(sp:0<s):
    routh a C z s E J dz ds=
      sqrt (H a C z s)/2*(dz^2+ds^2+E^2-J^2*potential a C z s):=by
  have hp:=H_pos a z cp sp
  have S:=sqrt_pos.mpr hp
  have S2:=sq_sqrt hp.le
  unfold routh lag td φd potential inversePotential
  rw [←S2,sqrt_sq S.le]
  field_simp [S.ne',sp.ne']
  <;>ring

theorem canonical_null_lag(a z E J:ℝ){C s:ℝ}(cp:0<C)(sp:0<s):
    lag a C z s (td a C z s E) 0 0 (φd a C z s J)=
      sqrt (H a C z s)/2*(-E^2+J^2*potential a C z s):=by
  unfold lag td φd potential inversePotential
  rw [←sq_sqrt (H_pos a z cp sp).le,sqrt_sq (sqrt_nonneg _)]
  field_simp [(sqrt_pos.mpr (H_pos a z cp sp)).ne',sp.ne'] <;>ring

#print axioms actual_null_constraint
#print axioms energy_momentum
#print axioms angular_momentum
#print axioms literal_routhian
#print axioms canonical_null_lag
end AdS5CFT4.Moduli.TwoCenter.NullOrbit
