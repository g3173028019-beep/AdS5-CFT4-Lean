import AdS5CFT4.Gauge.TTTExtrinsicGeometry
/-! Universal AdS5 Einstein--Hilbert + Gibbons--Hawking radial
ADM term (standard Gauss--Codazzi identity with spacelike normal).
Its cosmological and linear-trace pieces are an actual radial
total derivative, proved using the true local volume variation.
Subtracting only this explicitly exhibited boundary term gives the
quadratic/cubic radial kinetic factor of TTTRadialVertex. Tangential
curvature is independent and is not dropped from the full vertex. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitonCubic
open Matrix Real Filter
open scoped Topology BigOperators

theorem shape_factor (H D:M)(t z s:ℝ)(hn:(metric H t).det≠0):
    radialShape H D t z s=metric H t*metric (t•raisedSlope H D t) (s-z):=by
  change metric H t+(t*(s-z))•D=metric H t*(1+(s-z)•(t•raisedSlope H D t))
  unfold raisedSlope inv
  rw [mul_add,mul_one,Matrix.mul_smul,Matrix.mul_smul,←mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),one_mul,smul_smul,mul_comm (s-z) t]

theorem actual_shape_det_jet(H D:M)(z t:ℝ)(hn:(metric H t).det≠0):
    HasDerivAt (fun s=>(radialShape H D t z s).det)
      ((metric H t).det*t*(raisedSlope H D t).trace) z:=by
  let A:=t•raisedSlope H D t
  have C:HasDerivAt (fun s:ℝ=>s-z) 1 z:=(hasDerivAt_id' z).sub_const z
  have S:HasDerivAt (fun s:ℝ=> (metric A (s-z)).det) A.trace z:=by
    have h:0=(fun s:ℝ=>s-z) z:=(sub_self z).symm
    have J:= (det_jet A).comp_of_eq z C h
    rw [mul_one] at J
    exact J
  have J:=S.const_mul (metric H t).det
  have G:(fun s:ℝ=>(radialShape H D t z s).det)=(fun s=> (metric H t).det*(metric A (s-z)).det):=by
    funext s;rw [shape_factor H D t z s hn,Matrix.det_mul]
  rw [G]
  unfold A at J
  simpa only [Matrix.trace_smul,smul_eq_mul,mul_assoc] using J

theorem actual_shape_vol_jet(H D:M)(z t:ℝ)(hp:0<(metric H t).det):
    HasDerivAt (fun s=>sqrt (radialShape H D t z s).det)
      (vol H t*t*(raisedSlope H D t).trace/2) z:=by
  have J:=(actual_shape_det_jet H D z t hp.ne').sqrt
    (show (radialShape H D t z z).det≠0 by rw [shape_center];exact hp.ne')
  rw [shape_center] at J
  apply J.congr_deriv
  unfold vol
  field_simp [(sqrt_pos.mpr hp).ne']
  rw [sq_sqrt hp.le]
  ring

def boundaryWeight(H D:M)(z t s:ℝ):ℝ:=1/s^4*sqrt (radialShape H D t z s).det
theorem true_boundary_derivative {z t:ℝ}(zp:0<z)(H D:M)(hp:0<(metric H t).det):
    HasDerivAt (boundaryWeight H D z t)
      (-4/z^5*vol H t+1/z^4*(vol H t*t*(raisedSlope H D t).trace/2)) z:=by
  have C:HasDerivAt (fun s:ℝ=>1/s^4) (-4/z^5) z:=by
    have J:=(hasDerivAt_const z (1:ℝ)).fun_div ((hasDerivAt_id' z).pow 4) (pow_ne_zero 4 zp.ne')
    exact J.congr_deriv (by simp only [Pi.pow_apply];field_simp [zp.ne'];ring)
  have R:=actual_shape_vol_jet H D z t hp
  have U:=C.fun_mul R
  rw [shape_center] at U
  exact U

def radialADM (L z t:ℝ)(H D:M):ℝ:=
  L^5/z^5*vol H t*(extrinsicInvariant (raisedK L z t H D)+12/L^2)

theorem actual_removed_boundary {L z t:ℝ}(Lp:0<L)(zp:0<z)(H D:M)(hp:0<(metric H t).det):
    radialADM L z t H D=
    -6*L^3*deriv (boundaryWeight H D z t) z+radialAction L z H D t:=by
  rw [(true_boundary_derivative zp H D hp).deriv]
  unfold radialADM radialAction radialFactor
  rw [actual_K_invariant Lp zp H D hp.ne']
  unfold extrinsicInvariant
  field_simp [Lp.ne',zp.ne'] <;>ring

#print axioms actual_shape_vol_jet
#print axioms true_boundary_derivative
#print axioms actual_removed_boundary
end AdS5CFT4.Gauge.GravitonCubic
