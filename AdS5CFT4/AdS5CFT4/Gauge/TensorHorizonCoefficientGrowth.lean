import AdS5CFT4.Gauge.TensorHorizonFrobenius
/-! Quantitative finite-band bound for the actual regular-singular
tensor residual. The lower operator contains only shifted derivatives
of order at most two, and therefore at most quadratic growth of
Taylor coefficient multipliers. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Real Complex PowerSeries
open scoped PowerSeries
def lowSize (q κ:ℂ):ℝ:=41+5*‖q‖+2*‖κ‖
theorem shifted_norm_bound {m j d:ℕ} (dj:d≤j) (d2:d≤2) {Y:ℂ⟦X⟧} {M:ℝ}
    (p:0≤M) (H:∀r≤m,‖coeff r Y‖≤M):
    ‖coeff m (X^j*(derivative^[d]) Y)‖≤((m:ℝ)+2)^2*M:=by
  rw [coeff_X_pow_mul']
  by_cases e:j≤m
  · rw [if_pos e,coeff_iterate_derivative,norm_mul]
    have h:m-j+d≤m:=by omega
    have b:(↑((m-j+1).ascFactorial d):ℝ)≤((m:ℝ)+2)^2:=by
      have A:(↑(m-j):ℝ)≤m:=by exact_mod_cast Nat.sub_le m j
      have mn:(0:ℝ)≤m:=by positivity
      have jn:(0:ℝ)≤(↑(m-j):ℝ):=by positivity
      interval_cases d
      · simp only [Nat.ascFactorial_zero,Nat.cast_one]
        nlinarith [sq_nonneg (m:ℝ)]
      · simp only [Nat.ascFactorial_succ,Nat.ascFactorial_zero,add_zero,mul_one,Nat.cast_add,Nat.cast_one]
        nlinarith [sq_nonneg (m:ℝ)]
      · simp only [Nat.ascFactorial_succ,Nat.ascFactorial_zero,add_zero,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        have D:((↑(m-j):ℝ)+1+1)*((↑(m-j):ℝ)+1)≤((m:ℝ)+2)*((m:ℝ)+2):=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        nlinarith
    rw [Complex.norm_natCast]
    exact mul_le_mul b (H _ h) (norm_nonneg _) (by positivity)
  · rw [if_neg e,norm_zero];positivity
theorem lower_coeff_norm {m:ℕ} (q κ:ℂ) {Y:ℂ⟦X⟧} {M:ℝ} (p:0≤M) (H:∀r≤m,‖coeff r Y‖≤M):
    ‖coeff m (lowerOp q κ Y)‖≤lowSize q κ*((m:ℝ)+2)^2*M:=by
  let B:ℝ:=((m:ℝ)+2)^2*M
  have b:0≤B:=by unfold B;positivity
  have A (j:ℕ) (hj:2≤j):‖coeff m (X^j*derivative (derivative Y))‖≤B:=shifted_norm_bound hj le_rfl p H
  have D (j:ℕ) (hj:1≤j):‖coeff m (X^j*derivative Y)‖≤B:=shifted_norm_bound hj (by norm_num) p H
  have D1:‖coeff m (X*derivative Y)‖≤B:=by simpa only [pow_one] using D 1 (by norm_num)
  have V:‖coeff m (X*Y)‖≤B:=by
    have E:=shifted_norm_bound (d:=0) (j:=1) (m:=m) (Y:=Y) (M:=M) (by norm_num) (by norm_num) p H
    simpa only [Function.iterate_zero,id_eq,pow_one] using E
  have U:‖coeff m Y‖≤B:=(H m le_rfl).trans (by unfold B;nlinarith [mul_nonneg p (sq_nonneg (m:ℝ)),mul_nonneg p (show (0:ℝ)≤m from Nat.cast_nonneg _)])
  have P0:‖coeff m (lowP*derivative (derivative Y))‖≤26*B:=by
    unfold lowP
    simp only [add_mul,sub_mul,mul_assoc,map_add,map_sub,coeff_C_mul]
    have X2:‖(-10:ℂ)*coeff m (X^2*derivative (derivative Y))‖≤10*B:=by
      rw [norm_mul,show ‖(-10:ℂ)‖=10 by norm_num];exact mul_le_mul_of_nonneg_left (A 2 (by norm_num)) (by norm_num)
    have X3:‖(10:ℂ)*coeff m (X^3*derivative (derivative Y))‖≤10*B:=by
      rw [norm_mul,show ‖(10:ℂ)‖=10 by norm_num];exact mul_le_mul_of_nonneg_left (A 3 (by norm_num)) (by norm_num)
    have X4:‖(5:ℂ)*coeff m (X^4*derivative (derivative Y))‖≤5*B:=by
      rw [norm_mul,show ‖(5:ℂ)‖=5 by norm_num];exact mul_le_mul_of_nonneg_left (A 4 (by norm_num)) (by norm_num)
    have W:= (norm_sub_le ((-10:ℂ)*coeff m (X^2*derivative (derivative Y))+10*coeff m (X^3*derivative (derivative Y))) (5*coeff m (X^4*derivative (derivative Y)))).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add X2 X3)) X4)
    exact (norm_add_le _ _).trans ((add_le_add W (A 5 (by norm_num))).trans_eq (by ring))
  have Q0:‖coeff m (lowQ q*derivative Y)‖≤(15+2*‖q‖)*B:=by
    unfold lowQ
    simp only [add_mul,sub_mul,mul_assoc,map_add,map_sub,coeff_C_mul]
    have E:‖(-4:ℂ)-2*q‖≤4+2*‖q‖:=by
      apply (norm_sub_le _ _).trans
      rw [norm_mul,show ‖(-4:ℂ)‖=4 by norm_num,show ‖(2:ℂ)‖=2 by norm_num]
    have X1:‖((-4:ℂ)-2*q)*coeff m (X*derivative Y)‖≤(4+2*‖q‖)*B:=by
      rw [norm_mul];exact mul_le_mul E D1 (norm_nonneg _) (by positivity)
    have X2:‖(6:ℂ)*coeff m (X^2*derivative Y)‖≤6*B:=by
      rw [norm_mul,show ‖(6:ℂ)‖=6 by norm_num];exact mul_le_mul_of_nonneg_left (D 2 (by norm_num)) (by norm_num)
    have X3:‖(4:ℂ)*coeff m (X^3*derivative Y)‖≤4*B:=by
      rw [norm_mul,show ‖(4:ℂ)‖=4 by norm_num];exact mul_le_mul_of_nonneg_left (D 3 (by norm_num)) (by norm_num)
    have W:‖((-4:ℂ)-2*q)*coeff m (X*derivative Y)+6*coeff m (X^2*derivative Y)-4*coeff m (X^3*derivative Y)‖≤(4+2*‖q‖)*B+6*B+4*B:=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add X1 X2)) X3)
    have T:‖((-4:ℂ)-2*q)*coeff m (X*derivative Y)+6*coeff m (X^2*derivative Y)-4*coeff m (X^3*derivative Y)+coeff m (X^4*derivative Y)‖≤(4+2*‖q‖)*B+6*B+4*B+B:=
      (norm_add_le _ _).trans (add_le_add W (D 4 (by norm_num)))
    rw [sub_mul,mul_assoc] at T
    exact T.trans (by ring_nf; rfl)
  have R0:‖coeff m (seriesR q κ*Y)‖≤(3*‖q‖+2*‖κ‖)*B:=by
    unfold seriesR
    simp only [add_mul,mul_assoc,map_add,coeff_C_mul]
    have E:‖3*q-κ‖≤3*‖q‖+‖κ‖:=by
      apply (norm_sub_le _ _).trans
      rw [norm_mul,show ‖(3:ℂ)‖=3 by norm_num]
    have X1:‖(3*q-κ)*coeff m Y‖≤(3*‖q‖+‖κ‖)*B:=by rw [norm_mul];exact mul_le_mul E U (norm_nonneg _) (by positivity)
    have X2:‖κ*coeff m (X*Y)‖≤‖κ‖*B:=by rw [norm_mul];exact mul_le_mul_of_nonneg_left V (norm_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add X1 X2).trans_eq (by ring))
  unfold lowerOp;rw [map_add,map_add]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add P0 Q0)) R0).trans_eq (by unfold B lowSize;ring))
theorem tail_coefficient_bound (n:ℕ) (κ:ℂ) {Y:ℂ⟦X⟧} (E:residual (-(2:ℂ)*(n:ℂ)) κ Y=0) {m:ℕ}
    (hm:2*n≤m) {M:ℝ} (p:0≤M) (H:∀r≤m,‖coeff r Y‖≤M):
    ‖coeff (m+1) Y‖≤2*lowSize (-(2:ℂ)*(n:ℂ)) κ*M:=by
  let q:ℂ:=-(2:ℂ)*(n:ℂ)
  have Z:=congrArg (coeff m) E
  rw [residual_coeff,map_zero] at Z
  have Q:‖indicial q m‖*‖coeff (m+1) Y‖=‖coeff m (lowerOp q κ Y)‖:=by
    have A:indicial q m*coeff (m+1) Y= -coeff m (lowerOp q κ Y):=by linear_combination Z
    have B:=congrArg norm A
    simpa only [norm_mul,norm_neg] using B
  have L:(2:ℝ)*((m:ℝ)+1)^2≤‖indicial q m‖:=by
    have e:indicial q m=(4*((m:ℝ)+1)*((m:ℝ)+1-(n:ℝ)):ℝ):=by unfold indicial q;push_cast;ring
    rw [e,Complex.norm_real,Real.norm_eq_abs]
    have mn:(2:ℝ)*n≤m:=by exact_mod_cast hm
    have a:0≤4*((m:ℝ)+1)*((m:ℝ)+1-(n:ℝ)):=mul_nonneg (by positivity) (by linarith)
    rw [abs_of_nonneg a]
    nlinarith [mul_nonneg (show 0≤(m:ℝ)+1 by positivity) (show 0≤(m:ℝ)-2*n by linarith)]
  have U:((m:ℝ)+2)^2≤4*((m:ℝ)+1)^2:=by nlinarith [show (0:ℝ)≤m from Nat.cast_nonneg _,sq_nonneg (m:ℝ)]
  have S:0≤lowSize q κ:=by unfold lowSize;positivity
  have F:2*((m:ℝ)+1)^2*‖coeff (m+1) Y‖≤lowSize q κ*((m:ℝ)+2)^2*M:=
    (mul_le_mul_of_nonneg_right L (norm_nonneg _)).trans (Q.le.trans (lower_coeff_norm q κ p H))
  have G:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left U S) p
  have C:0<2*((m:ℝ)+1)^2:=by positivity
  apply le_of_mul_le_mul_left ?_ C
  exact F.trans (G.trans_eq (by ring))
#print axioms lower_coeff_norm
#print axioms tail_coefficient_bound
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

