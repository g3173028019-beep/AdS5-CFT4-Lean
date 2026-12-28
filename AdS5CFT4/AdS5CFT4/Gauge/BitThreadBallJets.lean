import AdS5CFT4.Gauge.BitThreadBallMetric
/-! Ordinary partial jets of the actual sphere defining
function and its diagonal second derivatives. The four
coordinate directions are evaluated on actual updates. -/
noncomputable section
namespace AdS5CFT4.Gauge.BitThread
open Real

theorem radial_jet {R z:ℝ}(Rp:0<R)(zp:0<z)(c:ℝ):
    HasDerivAt (fun s:ℝ=>(c+s^2-R^2)/(2*R*s)) ((z^2-c+R^2)/(2*R*z^2)) z:=by
  have N:=(((hasDerivAt_id' z).fun_pow 2).const_add c).sub_const (R^2)
  have D:HasDerivAt (fun s:ℝ=>2*R*s) (2*R) z:=by simpa using (hasDerivAt_id' z).const_mul (2*R)
  apply (N.div D (by positivity:2*R*z≠0)).congr_deriv
  field_simp [Rp.ne',zp.ne'] <;>ring

theorem spatial_jet {R z:ℝ}(Rp:0<R)(zp:0<z)(c x:ℝ):
    HasDerivAt (fun s:ℝ=>(s^2+c+z^2-R^2)/(2*R*z)) (x/(R*z)) x:=by
  have D:=((((hasDerivAt_id' x).fun_pow 2).add_const c).add_const (z^2)).sub_const (R^2)
  apply (D.div_const (2*R*z)).congr_deriv
  field_simp [Rp.ne',zp.ne'] <;>ring

theorem actual_u_jet {R:ℝ}(Rp:0<R)(X:X4)(zp:0<X 0)(i:Ix):
    HasDerivAt (fun s=>u R (Function.update X i s)) (u1 R X i) (X i):=by
  fin_cases i
  · simpa [u,u1,r2,Function.update_apply] using radial_jet Rp zp (r2 X)
  · convert spatial_jet Rp zp ((X 2)^2+(X 3)^2) (X 1) using 1
    · funext s; norm_num [u,r2,Function.update_apply];ring
    · norm_num [u1]
    · rfl
  · convert spatial_jet Rp zp ((X 1)^2+(X 3)^2) (X 2) using 1
    · funext s; norm_num [u,r2,Function.update_apply];ring
    · norm_num [u1]
    · rfl
  · convert spatial_jet Rp zp ((X 1)^2+(X 2)^2) (X 3) using 1
    · funext s; norm_num [u,r2,Function.update_apply];ring
    · norm_num [u1]
    · rfl

theorem radial_second {R z:ℝ}(Rp:0<R)(zp:0<z)(c:ℝ):
    HasDerivAt (fun s:ℝ=>(s^2-c+R^2)/(2*R*s^2)) ((c-R^2)/(R*z^3)) z:=by
  have N:=(((hasDerivAt_id' z).fun_pow 2).sub_const c).add_const (R^2)
  have D:=((hasDerivAt_id' z).fun_pow 2).const_mul (2*R)
  apply (N.div D (by positivity:2*R*z^2≠0)).congr_deriv
  field_simp [Rp.ne',zp.ne'] <;>ring

theorem actual_u2_jet {R:ℝ}(Rp:0<R)(X:X4)(zp:0<X 0)(i:Ix):
    HasDerivAt (fun s=>u1 R (Function.update X i s) i) (u2 R X i) (X i):=by
  fin_cases i
  · simpa [u1,u2,r2,Function.update_apply] using radial_second Rp zp (r2 X)
  · simpa [u1,u2,Function.update_apply] using (hasDerivAt_id' (X 1)).div_const (R*X 0)
  · simpa [u1,u2,Function.update_apply] using (hasDerivAt_id' (X 2)).div_const (R*X 0)
  · simpa [u1,u2,Function.update_apply] using (hasDerivAt_id' (X 3)).div_const (R*X 0)

#print axioms actual_u_jet
#print axioms actual_u2_jet
end AdS5CFT4.Gauge.BitThread
