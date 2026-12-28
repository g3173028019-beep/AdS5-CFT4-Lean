import AdS5CFT4.Gauge.STUCharged20Potential
/-! For nonconstant radial neutral STU scalars, the exact two-plane
internal metric kinetic term splits into the background neutral
trace and the traceless charged-plane current. Consequently there
is no hidden term proportional to radial derivatives of X_i in
the physical charged scalar Hessian. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCharged20
open Real Matrix

def aGrad(s t ds dt:ℝ):ℝ:=(s*ds+t*dt)/a s t
def dQ(A s t ds dt:ℝ):Two:=chart (aGrad s t ds dt) ds dt+A • (J*Q s t-Q s t*J)
def current(A s t ds dt:ℝ):Two:=Qinv s t*dQ A s t ds dt

theorem actual_aGrad {s t:ℝ→ℝ}{s0 t0 ds dt u:ℝ}(hs:HasDerivAt s ds u)
    (ht:HasDerivAt t dt u)(sv:s u=s0)(tv:t u=t0):
    HasDerivAt (fun r=>a (s r) (t r)) (aGrad s0 t0 ds dt) u:=by
  have H:HasDerivAt (fun r=>1+s r^2+t r^2) (2*s u*ds+2*t u*dt) u:=by
    convert (((hs.fun_pow 2).const_add 1).fun_add (ht.fun_pow 2)) using 1 <;>norm_num
  have P:0<1+s u^2+t u^2:=by positivity
  have F:=H.sqrt P.ne'
  unfold aGrad
  rw [←sv,←tv]
  unfold a
  apply F.congr_deriv
  field_simp [(sqrt_pos.mpr P).ne'] <;>ring

theorem exact_current_trace(A s t ds dt:ℝ):(current A s t ds dt).trace=0:=by
  have H:0<a s t:=by unfold a;positivity
  unfold current dQ Q Qinv chart aGrad
  norm_num [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,J,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply]
  field_simp [H.ne'] <;>ring

/-- T_i = X_i Q. P_i = dX_i Q + X_i DQ, with A the physical
SO(2) connection. Exact original inverse current on this block. -/
theorem exact_weighted_current {X:ℝ}(Xp:0<X)(dX A s t ds dt:ℝ):
    ((1/X) • Qinv s t)*(dX • Q s t+X • dQ A s t ds dt)=
      (dX/X) • (1:Two)+current A s t ds dt:=by
  rw [Matrix.mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,(chart_inverse s t).2]
  unfold current
  have E:X*(1/X)=1:=by field_simp [Xp.ne']
  rw [E,one_smul]
  congr 1
  ring

theorem exact_radial_split {X:ℝ}(Xp:0<X)(dX A s t ds dt:ℝ):
    ((((1/X) • Qinv s t)*(dX • Q s t+X • dQ A s t ds dt))^2).trace/4=
      (dX/X)^2/2+((current A s t ds dt)^2).trace/4:=by
  rw [exact_weighted_current Xp]
  rw [pow_two,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp only [Matrix.trace_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,
    Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,exact_current_trace,mul_zero]
  norm_num [pow_two]
  ring
#print axioms actual_aGrad
#print axioms exact_current_trace
#print axioms exact_radial_split
end AdS5CFT4.Gauge.STUCharged20
