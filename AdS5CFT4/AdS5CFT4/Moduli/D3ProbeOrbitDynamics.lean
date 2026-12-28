import AdS5CFT4.Moduli.D3ProbeOrbitKinematics
/-! Actual partial gradients and total derivative of the physical
polar D3 DBI Lagrangian. For a classical C2 motion satisfying its
Euler-Lagrange equations, derive conservation of canonical energy
and cyclic angular momentum, then the exact original radial
first integral. No assumption of a null or massive test geodesic. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeOrbit
open Real Filter

def warpPrime(L r:ℝ):ℝ:= -4*L^4/r^5
theorem actual_warp_jet {r:ℝ}(rp:0<r)(L:ℝ):HasDerivAt (warp L) (warpPrime L r) r:=by
  have J:=((hasDerivAt_const r (L^4)).div (hasDerivAt_pow 4 r) (pow_ne_zero _ rp.ne')).const_add 1
  apply J.congr_deriv
  unfold warpPrime
  field_simp [rp.ne'] <;>ring

def radialForce(L r u w:ℝ):ℝ:=
    -(warpPrime L r)*(1-sqrt (branch L r u w))/(warp L r)^2+
    (warpPrime L r*speedSq r u w+2*warp L r*r*w^2)/(2*warp L r*sqrt (branch L r u w))

theorem actual_orbit_total_jet(L:ℝ){R U W:ℝ→ℝ}{t dr du dw:ℝ}
    (rp:0<R t)(phys:0<branch L (R t) (U t) (W t))
    (hr:HasDerivAt R dr t)(hu:HasDerivAt U du t)(hw:HasDerivAt W dw t):
    HasDerivAt (fun t=>orbitLag L (R t) (U t) (W t))
      (radialForce L (R t) (U t) (W t)*dr+radialP L (R t) (U t) (W t)*du+
        angularP L (R t) (U t) (W t)*dw) t:=by
  have H:HasDerivAt (fun t=>warp L (R t)) (warpPrime L (R t)*dr) t:=(actual_warp_jet rp L).comp t hr
  have V:HasDerivAt (fun t=>speedSq (R t) (U t) (W t))
      (2*U t*du+2*R t*dr*(W t)^2+2*(R t)^2*W t*dw) t:=by
    have J:=(hu.pow 2).add ((hr.pow 2).mul (hw.pow 2))
    convert J using 1
    · rfl
    · simp [Pi.pow_apply] <;> ring
  have B:HasDerivAt (fun t=>branch L (R t) (U t) (W t))
      (-(warpPrime L (R t)*dr*speedSq (R t) (U t) (W t)+warp L (R t)*(2*U t*du+2*R t*dr*(W t)^2+2*(R t)^2*W t*dw))) t:=by
    exact (H.mul V).const_sub 1
  have J:=((B.sqrt phys.ne').const_sub 1).div H (warp_pos L (R t)).ne'
  apply J.congr_deriv
  unfold radialForce radialP angularP gamma
  field_simp [(sqrt_pos.mpr phys).ne',(warp_pos L (R t)).ne'] <;>ring

theorem true_momenta {L r u w:ℝ}(rp:0<r)(h:0<branch L r u w):
    HasDerivAt (fun v=>orbitLag L r v w) (radialP L r u w) u ∧
    HasDerivAt (fun v=>orbitLag L r u v) (angularP L r u w) w:=by
  constructor
  · have h:HasDerivAt (fun t=>orbitLag L r t w) _ u:=
      actual_orbit_total_jet (L:=L) (R:=fun _=>r) (U:=id) (W:=fun _=>w) rp h
        (hasDerivAt_const ..) (hasDerivAt_id u) (hasDerivAt_const ..)
    simpa using h
  · have h:HasDerivAt (fun t=>orbitLag L r u t) _ w:=
      actual_orbit_total_jet (L:=L) (R:=fun _=>r) (U:=fun _=>u) (W:=id) rp h
        (hasDerivAt_const ..) (hasDerivAt_const ..) (hasDerivAt_id w)
    simpa using h

theorem cyclic_angle_gradient(L r u w θ:ℝ):HasDerivAt (fun _=>orbitLag L r u w) 0 θ:=hasDerivAt_const ..

/-- A true classical Euler-Lagrange motion has equations
p_r' = ∂_r L and p_φ'=0. From these actual equations and the
original total derivative, the canonical energy derivative is
zero. These hypotheses scope the result to classical solutions. -/
theorem conserved_orbit_energy(L:ℝ){R U W:ℝ→ℝ}{t du dw:ℝ}
    (rp:0<R t)(phys:0<branch L (R t) (U t) (W t))
    (hr:HasDerivAt R (U t) t)(hu:HasDerivAt U du t)(hw:HasDerivAt W dw t)
    (ELr:HasDerivAt (fun t=>radialP L (R t) (U t) (W t)) (radialForce L (R t) (U t) (W t)) t)
    (ELθ:HasDerivAt (fun t=>angularP L (R t) (U t) (W t)) 0 t):
    HasDerivAt (fun t=>energy L (R t) (U t) (W t)) 0 t:=by
  have J:=((hu.mul ELr).add (hw.mul ELθ)).sub (actual_orbit_total_jet L rp phys hr hu hw)
  apply J.congr_deriv
  ring

theorem exact_radial_readout {L r u w:ℝ}(rp:0<r)(phys:0<branch L r u w):
    (1+warp L r*energy L r u w)^2*u^2=
      2*energy L r u w+(energy L r u w)^2*warp L r-(angularP L r u w)^2/r^2:=by
  let g:=gamma L r u w
  let e:=energy L r u w
  let j:=angularP L r u w
  let h:=warp L r
  have hp:0<h:=warp_pos L r
  have G:g=1+h*e:=energy_gamma_readout phys
  have B:g^2*branch L r u w=1:=by
    unfold g gamma
    rw [inv_pow,sq_sqrt phys.le,inv_mul_cancel₀ phys.ne']
  have S:g^2*speedSq r u w=2*e+e^2*h:=by
    have eq:g^2*speedSq r u w=(g^2-1)/h:=by
      apply (eq_div_iff hp.ne').mpr
      unfold branch at B
      linear_combination -B
    rw [eq,G]
    field_simp [hp.ne'];ring
  have J:j^2/r^2=g^2*r^2*w^2:=by unfold j angularP g;field_simp [rp.ne']
  change (1+h*e)^2*u^2=2*e+e^2*h-j^2/r^2
  rw [←G,J]
  unfold speedSq at S
  linear_combination S

def radialA(e:ℝ):ℝ:=e*(e+2)
def radialC(L e:ℝ):ℝ:=e^2*L^4
def radialNumerator(L e j r:ℝ):ℝ:=radialA e-j^2/r^2+radialC L e/r^4

theorem physical_first_integral {L r u w:ℝ}(rp:0<r)(phys:0<branch L r u w):
    (gamma L r u w)^2*u^2=radialNumerator L (energy L r u w) (angularP L r u w) r:=by
  rw [energy_gamma_readout phys,exact_radial_readout rp phys]
  unfold radialNumerator radialA radialC warp
  ring
#print axioms actual_orbit_total_jet
#print axioms true_momenta
#print axioms conserved_orbit_energy
#print axioms physical_first_integral
end AdS5CFT4.Moduli.ProbeOrbit
