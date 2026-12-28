import AdS5CFT4.Perturbative.BMNGenusOneTermDerivatives

/-! # Exact resummed squared/cubed denominator coefficient

Differentiate the previously proved paired cotangent sum twice,
with the actual locally uniform derivative bounds. Multiply by
sin⁴(π b) before simplifying. This produces a polynomial in
ordinary sin/cos functions divided only by powers of the positive
daughter momentum b, with no pole at nonzero integral b.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNGenusOne
open Real Set Filter
open scoped Topology BigOperators

def closedD (b : ℝ) :=
  -1/b^3+π*cot (π*b)/(2*b^2)+π^2/(2*b*(sin (π*b))^2)

def closedDD (b : ℝ) :=
  3/b^4-π*cot (π*b)/b^3-π^2/(b^2*(sin (π*b))^2)-
    π^3*cos (π*b)/(b*(sin (π*b))^3)

theorem sinPi_deriv (b : ℝ) : HasDerivAt (fun x=>sin (π*x)) (π*cos (π*b)) b := by
  have H:=(Real.hasDerivAt_sin (π*b)).comp b ((hasDerivAt_id b).const_mul π)
  convert H using 1 <;>simp [Function.comp_def] <;>ring

theorem cotPi_deriv {b : ℝ} (h : Regular b) :
    HasDerivAt (fun x=>cot (π*x)) (-π/(sin (π*b))^2) b := by
  have C:=(Real.hasDerivAt_cos (π*b)).comp b ((hasDerivAt_id b).const_mul π)
  have H:=C.div (sinPi_deriv b) (regular_sin_ne h)
  convert H using 1
  · funext x
    rw [Real.cot_eq_cos_div_sin]
    rfl
  · dsimp only [id,Function.comp_apply]
    field_simp [regular_sin_ne h]
    nlinarith [sin_sq_add_cos_sq (π*b)]

theorem closed_derivative {b : ℝ} (h : Regular b) : HasDerivAt closed (closedD b) b := by
  have hb:=h.1
  have B:=(hasDerivAt_id b).pow 2
  have D1:=(hasDerivAt_const b (1:ℝ)).div (B.const_mul 2) (by change 2*b^2≠0;positivity)
  have D2:=((cotPi_deriv h).const_mul π).div ((hasDerivAt_id b).const_mul 2) (by change 2*b≠0;positivity)
  have D:=D1.sub D2
  convert D using 1
  · funext x
    rfl
  · unfold closedD
    simp only [id_eq,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,mul_zero,
      zero_mul,zero_sub]
    simp only [Real.cot_eq_cos_div_sin]
    field_simp [hb.ne',regular_sin_ne h]
    ring_nf
    all_goals
      have S' : sin (b*π)≠0 := by rw [mul_comm];exact regular_sin_ne h
      field_simp [S'] <;>ring

theorem closedD_derivative {b : ℝ} (h : Regular b) : HasDerivAt closedD (closedDD b) b := by
  have hb:=h.1
  have S:=regular_sin_ne h
  have D1:= (hasDerivAt_const b (-1:ℝ)).div ((hasDerivAt_id b).pow 3) (by change b^3≠0;positivity)
  have D2:=((cotPi_deriv h).const_mul π).div (((hasDerivAt_id b).pow 2).const_mul 2) (by change 2*b^2≠0;positivity)
  have D3:= (hasDerivAt_const b (π^2)).div
    ((((hasDerivAt_id b).mul ((sinPi_deriv b).pow 2))).const_mul 2)
    (mul_ne_zero (by norm_num) (mul_ne_zero hb.ne' (pow_ne_zero 2 S)))
  have D:=(D1.add D2).add D3
  convert D using 1
  · funext x
    simp only [closedD,Pi.add_apply,Pi.div_apply,Pi.pow_apply,Pi.mul_apply,id_eq]
    rw [mul_assoc (2:ℝ) x]
  · unfold closedDD
    simp only [id_eq,Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,
      pow_one,mul_one,one_mul,zero_mul,mul_zero,zero_sub]
    simp only [Real.cot_eq_cos_div_sin]
    field_simp [hb.ne',S]
    ring_nf
    all_goals
      have S' : sin (b*π)≠0 := by rwa [mul_comm]
      field_simp [S'] <;>ring

theorem sum_first_closed {b : ℝ} (h : Regular b) :
    (∑' m:ℕ,dterm b m)=closedD b := by
  have E : (fun x=>∑' m:ℕ,term x m) =ᶠ[𝓝 b] closed := by
    have R:=radius_positive h
    filter_upwards [Ioo_mem_nhds (show b-radius b<b by linarith)
      (show b<b+radius b by linarith)] with y hy
    exact actual_cot_sum (local_regular h hy)
  have D:= (closed_derivative h).congr_of_eventuallyEq E
  exact (actual_tsum_first_derivative h).deriv.symm.trans D.deriv

theorem sum_second_closed {b : ℝ} (h : Regular b) :
    (∑' m:ℕ,ddterm b m)=closedDD b := by
  have E : (fun x=>∑' m:ℕ,dterm x m) =ᶠ[𝓝 b] closedD := by
    have R:=radius_positive h
    filter_upwards [Ioo_mem_nhds (show b-radius b<b by linarith)
      (show b<b+radius b by linarith)] with y hy
    exact sum_first_closed (local_regular h hy)
  have D:= (closedD_derivative h).congr_of_eventuallyEq E
  exact (actual_tsum_second_derivative h).deriv.symm.trans D.deriv

def weightedMode (b : ℝ) (m : ℕ) := ((m:ℝ)+1)^2*(term b m)^3

theorem weighted_mode_derivatives {b : ℝ} (h : Regular b) (m : ℕ) :
    weightedMode b m=(3/(8*b))*dterm b m+(1/8)*ddterm b m := by
  unfold weightedMode dterm ddterm term den
  have E:=den_ne h m
  unfold den at E
  field_simp [h.1.ne',E]
  ring

theorem weighted_mode_summable {b : ℝ} (h : Regular b) : Summable (weightedMode b) := by
  apply (((dterm_summable h).mul_left (3/(8*b))).add
    ((ddterm_summable h).mul_left (1/8))).congr
  intro m
  exact (weighted_mode_derivatives h m).symm

theorem actual_summed_mode {b : ℝ} (h : Regular b) :
    sin (π*b)^4*(∑' m:ℕ,weightedMode b m)=
      π*sin (π*b)^3*cos (π*b)/(16*b^3)+π^2*sin (π*b)^2/(16*b^2)-
        π^3*sin (π*b)*cos (π*b)/(8*b) := by
  simp_rw [weighted_mode_derivatives h]
  rw [Summable.tsum_add ((dterm_summable h).mul_left _) ((ddterm_summable h).mul_left _),
    tsum_mul_left,tsum_mul_left,sum_first_closed h,sum_second_closed h]
  unfold closedD closedDD
  rw [Real.cot_eq_cos_div_sin]
  field_simp [h.1.ne',regular_sin_ne h]
  ring

#print axioms actual_summed_mode
end AdS5CFT4.Perturbative.BMNGenusOne
