import AdS5CFT4.Gauge.CurrentHorizonFormal
import AdS5CFT4.Gauge.TensorHorizonRadius
/-! New Maxwell operator differs from tensor by an explicit lower-order
finite polynomial. Reuse actual prefix-geometric theorem and old
finite-band norm estimates for shared part; measure the correction
separately. This yields positive convergence radius for the actual
locally regular Maxwell solutions. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentHorizon
open Real Complex PowerSeries
open scoped PowerSeries
open AdS5CFT4.Gauge.TensorMomentum.Frobenius (indicial shifted_norm_bound prefix_geometric)
def correction(q:ℂ)(Y:ℂ⟦X⟧):ℂ⟦X⟧:=
  C (-8)*(X*derivative Y)+C 12*(X^2*derivative Y)-C 8*(X^3*derivative Y)+C 2*(X^4*derivative Y)+C (-2*q)*Y
theorem actual_lower_split(q κ:ℂ)(Y:ℂ⟦X⟧):
    lowerOp q κ Y=AdS5CFT4.Gauge.TensorMomentum.Frobenius.lowerOp q κ Y+correction q Y:=by
  unfold lowerOp AdS5CFT4.Gauge.TensorMomentum.Frobenius.lowerOp lowQ AdS5CFT4.Gauge.TensorMomentum.Frobenius.lowQ lowR AdS5CFT4.Gauge.TensorMomentum.Frobenius.seriesR correction
  simp only [map_add,map_sub,map_mul,map_neg,map_ofNat]
  ring
def lowSize(q κ:ℂ):ℝ:=AdS5CFT4.Gauge.TensorMomentum.Frobenius.lowSize q κ+30+2*‖q‖
theorem correction_norm {m:ℕ}(q:ℂ){Y:ℂ⟦X⟧}{M:ℝ}(hM:0≤M)(H:∀r≤m,‖coeff r Y‖≤M):
    ‖coeff m (correction q Y)‖≤(30+2*‖q‖)*((m:ℝ)+2)^2*M:=by
  let B:ℝ:=((m:ℝ)+2)^2*M
  have b:0≤B:=by unfold B;positivity
  have A(j:ℕ)(hj:1≤j):‖coeff m (X^j*derivative Y)‖≤B:=shifted_norm_bound hj (by norm_num) hM H
  have A1:‖coeff m (X*derivative Y)‖≤B:=by simpa only [pow_one] using A 1 (by norm_num)
  have U:‖coeff m Y‖≤B:=(H m le_rfl).trans (by unfold B;nlinarith [mul_nonneg hM (sq_nonneg (m:ℝ)),mul_nonneg hM (show (0:ℝ)≤m from Nat.cast_nonneg _)])
  have E1:‖(-8:ℂ)*coeff m (X*derivative Y)‖≤8*B:=by
    rw [norm_mul,show ‖(-8:ℂ)‖=8 by norm_num];exact mul_le_mul_of_nonneg_left A1 (by norm_num)
  have E2:‖(12:ℂ)*coeff m (X^2*derivative Y)‖≤12*B:=by
    rw [norm_mul,show ‖(12:ℂ)‖=12 by norm_num];exact mul_le_mul_of_nonneg_left (A 2 (by norm_num)) (by norm_num)
  have E3:‖(8:ℂ)*coeff m (X^3*derivative Y)‖≤8*B:=by
    rw [norm_mul,show ‖(8:ℂ)‖=8 by norm_num];exact mul_le_mul_of_nonneg_left (A 3 (by norm_num)) (by norm_num)
  have E4:‖(2:ℂ)*coeff m (X^4*derivative Y)‖≤2*B:=by
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num];exact mul_le_mul_of_nonneg_left (A 4 (by norm_num)) (by norm_num)
  have E5:‖(-2*q)*coeff m Y‖≤2*‖q‖*B:=by
    rw [norm_mul,norm_mul,show ‖(-2:ℂ)‖=2 by norm_num]
    exact mul_le_mul_of_nonneg_left U (by positivity)
  unfold correction
  simp only [map_add,map_sub,coeff_C_mul]
  exact (norm_add_le _ _).trans ((add_le_add
     ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add E1 E2)) E3)) E4)) E5).trans_eq (by unfold B;ring))
theorem actual_lower_bound {m:ℕ}(q κ:ℂ){Y:ℂ⟦X⟧}{M:ℝ}(hM:0≤M)(H:∀r≤m,‖coeff r Y‖≤M):
    ‖coeff m (lowerOp q κ Y)‖≤lowSize q κ*((m:ℝ)+2)^2*M:=by
  rw [actual_lower_split,map_add]
  exact (norm_add_le _ _).trans ((add_le_add (AdS5CFT4.Gauge.TensorMomentum.Frobenius.lower_coeff_norm q κ hM H)
     (correction_norm q hM H)).trans_eq (by unfold lowSize;ring))
theorem actual_tail_bound(n:ℕ)(κ:ℂ){Y:ℂ⟦X⟧}(E:residual (horizonQ n) κ Y=0)
    {m:ℕ}(hm:2*n≤m){M:ℝ}(p:0≤M)(H:∀r≤m,‖coeff r Y‖≤M):
    ‖coeff (m+1) Y‖≤2*lowSize (horizonQ n) κ*M:=by
  let q:=horizonQ n
  have Z:=congrArg (coeff m) E
  rw [residual_coeff,map_zero] at Z
  have Q:‖indicial q m‖*‖coeff (m+1) Y‖=‖coeff m (lowerOp q κ Y)‖:=by
    have A:indicial q m*coeff (m+1) Y= -coeff m (lowerOp q κ Y):=by linear_combination Z
    simpa only [norm_mul,norm_neg] using congrArg norm A
  have L:(2:ℝ)*((m:ℝ)+1)^2≤‖indicial q m‖:=by
    have e:indicial q m=(4*((m:ℝ)+1)*((m:ℝ)+1-(n:ℝ)):ℝ):=by unfold indicial q horizonQ;push_cast;ring
    rw [e,Complex.norm_real,Real.norm_eq_abs]
    have mn:(2:ℝ)*n≤m:=by exact_mod_cast hm
    have a:0≤4*((m:ℝ)+1)*((m:ℝ)+1-(n:ℝ)):=mul_nonneg (by positivity) (by linarith)
    rw [abs_of_nonneg a]
    nlinarith [mul_nonneg (show 0≤(m:ℝ)+1 by positivity) (show 0≤(m:ℝ)-2*n by linarith)]
  have U:((m:ℝ)+2)^2≤4*((m:ℝ)+1)^2:=by nlinarith [show (0:ℝ)≤m from Nat.cast_nonneg _,sq_nonneg (m:ℝ)]
  have S:0≤lowSize q κ:=by unfold lowSize AdS5CFT4.Gauge.TensorMomentum.Frobenius.lowSize;positivity
  have F:2*((m:ℝ)+1)^2*‖coeff (m+1) Y‖≤lowSize q κ*((m:ℝ)+2)^2*M:=
    (mul_le_mul_of_nonneg_right L (norm_nonneg _)).trans (Q.le.trans (actual_lower_bound q κ p H))
  have G:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left U S) p
  have C:0<2*((m:ℝ)+1)^2:=by positivity
  apply le_of_mul_le_mul_left ?_ C
  exact F.trans (G.trans_eq (by ring))
theorem actual_exponential {n:ℕ}(κ:ℂ)(Y:ℂ⟦X⟧)(E:residual (horizonQ n) κ Y=0):
    ∃D S:ℝ,0<D∧1≤S∧∀m:ℕ,‖coeff m Y‖≤D*S^m:=by
  let S:=2*lowSize (horizonQ n) κ
  have s:1≤S:=by unfold S lowSize AdS5CFT4.Gauge.TensorMomentum.Frobenius.lowSize;linarith [norm_nonneg (horizonQ n),norm_nonneg κ]
  obtain ⟨D,p,A⟩:=prefix_geometric (a:=fun r=>coeff r Y) (N:=2*n) s
     (fun m hm M p H=>actual_tail_bound n κ E hm p H)
  exact ⟨D,S,p,s,A⟩
#print axioms actual_lower_split
#print axioms actual_exponential
end AdS5CFT4.Gauge.CurrentHorizon
