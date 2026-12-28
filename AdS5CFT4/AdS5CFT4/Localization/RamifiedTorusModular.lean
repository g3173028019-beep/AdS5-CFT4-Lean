import AdS5CFT4.Localization.RamifiedTorusPoisson
/-! # Ramified harmonic S/T covariance actually derived
The selected normal/tangent metric ratio d is unchanged; the true
dual n-sum is a shifted real quadratic lattice with a literal quarter
turn. Convention e enters the Boltzmann weight with a minus sign. -/
noncomputable section
open Real Complex
namespace AdS5CFT4.Localization.RamifiedTorus
def denom (x y : ℝ) : ℝ := x^2+y^2
def sx (x y : ℝ) : ℝ := -x/denom x y
def sy (x y : ℝ) : ℝ := y/denom x y
theorem denom_pos (x : ℝ) {y : ℝ} (hy : 0<y) : 0<denom x y := by unfold denom;positivity
def quarterTurn : Pair≃Pair where
  toFun p:=(p.2,-p.1)
  invFun p:=(-p.2,p.1)
  left_inv p:=by simp
  right_inv p:=by simp
theorem dual_S_term (d x : ℝ) {y : ℝ} (hy : 0<y) (a e : ℝ) (p : Pair) :
    dualWeight d (sx x y) (sy x y) e (-a) p=
      dualWeight d x y a e (quarterTurn p) := by
  unfold dualWeight sx sy denom quarterTurn
  congr 1
  have H : x^2+y^2≠0 := (denom_pos x hy).ne'
  simp only [Equiv.coe_fn_mk,Int.cast_neg]
  field_simp [hy.ne',H];ring
theorem dual_S (d x : ℝ) {y : ℝ} (hy : 0<y) (a e : ℝ) :
    dualTheta d (sx x y) (sy x y) e (-a)=dualTheta d x y a e := by
  unfold dualTheta
  simp_rw [dual_S_term d x hy]
  exact quarterTurn.tsum_eq _
theorem theta_S {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    theta d (sx x y) (sy x y) e (-a)=(Real.sqrt (denom x y):ℂ)*theta d x y a e := by
  have D:=denom_pos x hy
  have Y:0<sy x y:=div_pos hy D
  rw [poisson_theta hd Y,poisson_theta hd hy,dual_S d x hy]
  unfold sy
  rw [show y/denom x y/d=y/d/denom x y by ring,Real.sqrt_div (div_nonneg hy.le hd.le)]
  push_cast
  field_simp [(sqrt_pos.2 (div_pos hy hd)).ne',(sqrt_pos.2 D).ne']
  <;> ring
theorem weight_T (d x y a e : ℝ) (m n : ℤ) :
    weight d (x+1) y a (e-a) m n=weight d x y a e m n := by
  unfold weight
  have E : (((-π*y*(d*((m:ℝ)-a)^2+d⁻¹*(n:ℝ)^2):ℝ):ℂ)+
    2*π*Complex.I*((((x+1)*((m:ℝ)-a)-(e-a))*(n:ℝ):ℝ):ℂ)) =
    (((-π*y*(d*((m:ℝ)-a)^2+d⁻¹*(n:ℝ)^2):ℝ):ℂ)+
      2*π*Complex.I*(((x*((m:ℝ)-a)-e)*(n:ℝ):ℝ):ℂ))+
      ((m*n:ℤ):ℂ)*(2*π*Complex.I) := by push_cast;ring
  rw [E,Complex.exp_add,exp_int_mul_two_pi_mul_I,mul_one]
theorem theta_T (d x y a e : ℝ) :
    theta d (x+1) y a (e-a)=theta d x y a e := by
  unfold theta; simp_rw [weight_T]
def normalized (d x y a e : ℝ) : ℂ :=
  (Real.sqrt (y/d):ℂ)*theta d x y a e
theorem normalized_S {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    normalized d (sx x y) (sy x y) e (-a)=normalized d x y a e := by
  unfold normalized
  rw [theta_S hd hy]
  unfold sy
  rw [show y/denom x y/d=y/d/denom x y by ring,Real.sqrt_div (div_nonneg hy.le hd.le)]
  push_cast
  field_simp [(sqrt_pos.2 (denom_pos x hy)).ne']
theorem normalized_T (d x y a e : ℝ) :
    normalized d (x+1) y a (e-a)=normalized d x y a e := by simp [normalized,theta_T]
#print axioms theta_S
#print axioms theta_T
#print axioms normalized_S
end AdS5CFT4.Localization.RamifiedTorus
