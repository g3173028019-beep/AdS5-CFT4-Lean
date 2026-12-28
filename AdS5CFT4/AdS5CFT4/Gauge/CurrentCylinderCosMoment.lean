import AdS5CFT4.Gauge.CurrentCylinderKernel
/-! Exact Fourier moments of the true cylinder distance kernel.
Derive by integrated cosine recurrence and boundedness, rather
than imposing the expected global normal frequencies. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder
open Real Filter Set MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Protected.GlobalCylinder (int_cos_zero)
def f(c:ℝ)(n:ℕ)(θ:ℝ):ℝ:=cos ((n:ℝ)*θ)/D c θ
def moment(c:ℝ)(n:ℕ):ℝ:=∫θ in (0:ℝ)..π,f c n θ
lemma cont_f {c:ℝ}(cp:1<c)(n:ℕ):Continuous (f c n):=
by
  have A : Continuous (fun θ:ℝ=>cos ((n:ℝ)*θ)) := continuous_cos.comp (continuous_const.mul continuous_id)
  exact A.div (continuous_const.sub continuous_cos) (fun θ=>(D_pos cp θ).ne')
lemma int_f {c:ℝ}(cp:1<c)(n:ℕ):IntervalIntegrable (f c n) volume 0 π:=
  (cont_f cp n).intervalIntegrable _ _
theorem recurrence {c:ℝ}(cp:1<c)(n:ℕ):
    2*c*moment c (n+1)-moment c (n+2)-moment c n=0:=by
  have H:(∫θ in (0:ℝ)..π,2*c*f c (n+1) θ-f c (n+2) θ-f c n θ)=2*c*moment c (n+1)-moment c (n+2)-moment c n:=by
    rw [intervalIntegral.integral_sub ((int_f cp (n+1)).const_mul _ |>.sub (int_f cp (n+2))) (int_f cp n),
        intervalIntegral.integral_sub ((int_f cp (n+1)).const_mul _) (int_f cp (n+2)),
        intervalIntegral.integral_const_mul]
    rfl
  have E:(∫θ in (0:ℝ)..π,2*c*f c (n+1) θ-f c (n+2) θ-f c n θ)=
      ∫θ in (0:ℝ)..π,2*cos ((n+1:ℝ)*θ):=by
    apply intervalIntegral.integral_congr
    intro θ _
    unfold f
    push_cast
    rw [show ((n:ℝ)+2)*θ=((n:ℝ)+1)*θ+θ by ring,
        show (n:ℝ)*θ=((n:ℝ)+1)*θ-θ by ring,cos_add,cos_sub]
    have d:D c θ≠0:=(D_pos cp θ).ne'
    field_simp [d]
    unfold D
    ring
  rw [←H,E,intervalIntegral.integral_const_mul]
  have Q:=int_cos_zero (n+1:ℤ) (by omega)
  push_cast at Q
  rw [Q,mul_zero]
theorem initial {c:ℝ}(cp:1<c):c*moment c 0-moment c 1=π:=by
  rw [moment,moment,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub ((int_f cp 0).const_mul _) (int_f cp 1)]
  calc
    _=(∫θ in (0:ℝ)..π,(1:ℝ)):=by
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [f,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,cos_zero]
      have d:D c θ≠0:=(D_pos cp θ).ne'
      field_simp [d]
      rfl
    _=_:=by simp
lemma moment_bound {c:ℝ}(cp:1<c)(n:ℕ):|moment c n|≤π/(c-1):=by
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=π)
      (f:=f c n) (C:=(c-1)⁻¹) (fun θ _=>by
        rw [Real.norm_eq_abs,f,abs_div,abs_of_pos (D_pos cp θ),←one_div]
        calc
          _≤1/D c θ:=div_le_div_of_nonneg_right (abs_cos_le_one _) (D_pos cp θ).le
          _≤_:=div_le_div_of_nonneg_left (by positivity) (by positivity) (by unfold D;linarith [cos_le_one θ]))
  simpa [moment,Real.norm_eq_abs,abs_of_pos pi_pos,div_eq_mul_inv,mul_comm] using h

theorem exact_moment {r c:ℝ}(rp:0<r)(rh:r<1)(cp:1<c)(H:2*c*r=1+r^2)(n:ℕ):
    moment c n=2*π*r^(n+1)/(1-r^2):=by
  let d:=fun k:ℕ=>moment c (k+1)-r*moment c k
  have step(k:ℕ):r*d (k+1)=d k:=by
    dsimp [d]
    have E:=recurrence cp k
    linear_combination -r*E + (moment c (k+1))*H
  have eq(k:ℕ):r^k*d k=d 0:=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [pow_succ,mul_assoc,step,ih]
  have B(k:ℕ):|d k|≤(1+r)*(π/(c-1)):=by
    dsimp [d]
    calc
      _≤|moment c (k+1)|+|r*moment c k|:=abs_sub _ _
      _≤(1+r)*(π/(c-1)):=by
        rw [abs_mul,abs_of_pos rp]
        nlinarith [moment_bound cp (k+1),mul_le_mul_of_nonneg_left (moment_bound cp k) rp.le]
  have M(k:ℕ):|d 0|≤r^k*((1+r)*(π/(c-1))):=by
    rw [←eq k,abs_mul,abs_of_pos (pow_pos rp _)]
    exact mul_le_mul_of_nonneg_left (B k) (pow_pos rp _).le
  have Z:|d 0|≤0:=by
    have T: Tendsto (fun k:ℕ=>r^k*((1+r)*(π/(c-1)))) atTop (𝓝 0):=by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le rh).mul_const ((1+r)*(π/(c-1)))
    exact ge_of_tendsto T (Eventually.of_forall M)
  have dz:d 0=0:=abs_nonpos_iff.mp Z
  have A(k:ℕ):d k=0:= (mul_eq_zero.mp ((eq k).trans dz)).resolve_left (pow_ne_zero _ rp.ne')
  have W(k:ℕ):moment c k=r^k*moment c 0:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      have Q:=A k
      dsimp [d] at Q
      rw [sub_eq_zero.mp Q,ih,pow_succ]
      ring
  have I:=initial cp
  rw [W 1,pow_one] at I
  have P:moment c 0=2*π*r/(1-r^2):=by
    have F:0<1-r^2:=by nlinarith [sq_nonneg (r-1)]
    apply (eq_div_iff F.ne').2
    linear_combination 2*r*I-moment c 0*H
  rw [W,P,pow_succ]
  ring
#print axioms exact_moment
end AdS5CFT4.Gauge.CurrentCylinder
