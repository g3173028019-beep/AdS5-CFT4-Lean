import AdS5CFT4.Perturbative.BMNGenusOneLocal

/-! # Actual twice differentiated cotangent denominator sum

All derivatives are justified on an explicit interval avoiding every
integer resonance. This is not a formal differentiation of a divergent
sum of separate simple poles.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNGenusOne
open Real Set Filter
open scoped Topology

def dterm (b : ℝ) (m : ℕ) := 2*b*(term b m)^2
def ddterm (b : ℝ) (m : ℕ) := 2*(term b m)^2+8*b^2*(term b m)^3

theorem term_derivative {b : ℝ} (h : Regular b) (m : ℕ) :
    HasDerivAt (fun x=>term x m) (dterm b m) b := by
  have D := (hasDerivAt_const b (((m:ℝ)+1)^2)).sub ((hasDerivAt_id b).pow 2)
  have I := D.inv (den_ne h m)
  convert I using 1
  · funext x;rfl
  · simp [dterm,term,den,Pi.sub_apply,Pi.pow_apply,inv_pow,div_eq_mul_inv] <;>ring

theorem dterm_derivative {b : ℝ} (h : Regular b) (m : ℕ) :
    HasDerivAt (fun x=>dterm x m) (ddterm b m) b := by
  have D := ((hasDerivAt_id b).const_mul 2).mul ((term_derivative h m).pow 2)
  convert D using 1
  · funext x;rfl
  · simp [ddterm,dterm,Pi.pow_apply] <;>ring

theorem dterm_summable {b : ℝ} (h : Regular b) : Summable (dterm b) := by
  apply ((abs_term_square_summable h).mul_left (2*|b|)).of_norm_bounded
  intro m
  unfold dterm
  simp [Real.norm_eq_abs,abs_mul,abs_pow]

def localSize (b : ℝ) := |b| +radius b

theorem localSize_nonneg {b : ℝ} (h : Regular b) : 0≤localSize b :=
  add_nonneg (abs_nonneg _) (radius_positive h).le

theorem dterm_bound {b y : ℝ} (h : Regular b) (hy : y∈localInterval b) (m : ℕ) :
    ‖dterm y m‖≤32*localSize b*|term b m| ^2 := by
  have A := local_abs_le hy
  have B := local_term_bound h hy m
  have C := pow_le_pow_left₀ (abs_nonneg (term y m)) B 2
  simp only [mul_pow] at C
  unfold dterm
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_pow]
  calc
    _ ≤ 2*localSize b*(4^2*|term b m| ^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left A (by norm_num)) C (sq_nonneg _) (by
        have P:=localSize_nonneg h;positivity)
    _ = _ := by ring

theorem ddterm_bound {b y : ℝ} (h : Regular b) (hy : y∈localInterval b) (m : ℕ) :
    ‖ddterm y m‖≤32*|term b m| ^2+512*(localSize b)^2*|term b m| ^3 := by
  have A := local_abs_le hy
  have B := local_term_bound h hy m
  have C := pow_le_pow_left₀ (abs_nonneg (term y m)) B 2
  have D := pow_le_pow_left₀ (abs_nonneg (term y m)) B 3
  have E := pow_le_pow_left₀ (abs_nonneg y) A 2
  simp only [mul_pow] at C D
  unfold ddterm
  apply (norm_add_le _ _).trans
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),
    abs_of_nonneg (by norm_num : 0≤(8:ℝ))]
  calc
    _ ≤ 2*(4^2*|term b m| ^2)+8*(localSize b)^2*(4^3*|term b m| ^3) :=
      add_le_add (mul_le_mul_of_nonneg_left C (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_left E (by norm_num)) D (pow_nonneg (abs_nonneg _) _) (by positivity))
    _ = _ := by ring

theorem actual_tsum_first_derivative {b : ℝ} (h : Regular b) :
    HasDerivAt (fun x=>∑' m:ℕ,term x m) (∑' m:ℕ,dterm b m) b := by
  apply hasDerivAt_tsum_of_isPreconnected (g:=fun m x=>term x m)
    (g':=fun m x=>dterm x m) (t:=localInterval b) (y₀:=b)
    ((abs_term_square_summable h).mul_left (32*localSize b))
  · exact isOpen_Ioo
  · exact isPreconnected_Ioo
  · intro m y hy;exact term_derivative (local_regular h hy) m
  · intro m y hy;exact dterm_bound h hy m
  · exact center_mem h
  · exact term_summable h
  · exact center_mem h

theorem actual_tsum_second_derivative {b : ℝ} (h : Regular b) :
    HasDerivAt (fun x=>∑' m:ℕ,dterm x m) (∑' m:ℕ,ddterm b m) b := by
  apply hasDerivAt_tsum_of_isPreconnected (g:=fun m x=>dterm x m)
    (g':=fun m x=>ddterm x m) (t:=localInterval b) (y₀:=b)
    (((abs_term_square_summable h).mul_left 32).add
      ((abs_term_cube_summable h).mul_left (512*(localSize b)^2)))
  · exact isOpen_Ioo
  · exact isPreconnected_Ioo
  · intro m y hy;exact dterm_derivative (local_regular h hy) m
  · intro m y hy;exact ddterm_bound h hy m
  · exact center_mem h
  · exact dterm_summable h
  · exact center_mem h

theorem ddterm_summable {b : ℝ} (h : Regular b) : Summable (ddterm b) := by
  apply (((abs_term_square_summable h).mul_left 32).add
      ((abs_term_cube_summable h).mul_left (512*(localSize b)^2))).of_norm_bounded
  intro m
  exact ddterm_bound h (center_mem h) m

#print axioms actual_tsum_first_derivative
#print axioms actual_tsum_second_derivative
end AdS5CFT4.Perturbative.BMNGenusOne
