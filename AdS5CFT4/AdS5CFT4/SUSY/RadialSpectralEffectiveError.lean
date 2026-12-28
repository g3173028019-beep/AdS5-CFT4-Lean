import AdS5CFT4.SUSY.RadialSpectralEffective

/-! A quantitative finite-r error estimate when the true
first visible energy is isolated by a positive gap.
Neither a finite upper energy cutoff nor finite unsmeared
energy moment is needed: the original total reference
mass controls the excited contribution. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialSpectralInverse
open Real Filter Set
open scoped Topology Classical

def shiftedCell (f:ℝ→ℝ)(a e t:ℝ):ℝ:=f e*exp (-t*(e-a))
def excessCell (f:ℝ→ℝ)(a e t:ℝ):ℝ:=f e*((e-a)*exp (-t*(e-a)))
def errorFactor (δ t:ℝ):ℝ:=(2/t)*exp (-(t/2)*δ)

lemma shifted_cell_read(f:ℝ→ℝ)(a e t:ℝ):
    shiftedCell f a e t=exp (t*a)*momentCell f 0 e t:=by
  unfold shiftedCell momentCell
  rw [pow_zero,one_mul,mul_comm (exp (t*a)) _,mul_assoc,←exp_add]
  congr 2;ring

lemma excess_cell_read(f:ℝ→ℝ)(a e t:ℝ):
    excessCell f a e t=exp (t*a)*(momentCell f 1 e t-a*momentCell f 0 e t):=by
  unfold excessCell momentCell
  have E:exp (-t*(e-a))=exp (t*a)*exp (-t*e):=by rw [←exp_add];congr 1;ring
  rw [E]
  ring

lemma excess_point_bound (f:ℝ→ℝ)(P:∀e,0≤f e)(a δ:ℝ)(D:0<δ)
    (G:∀e,e≠a→f e≠0→a+δ≤e){t:ℝ}(T:0<t)(e:ℝ):
    0≤excessCell f a e t ∧ excessCell f a e t≤f e*errorFactor δ t:=by
  by_cases E:e=a
  · subst e
    simp only [excessCell,sub_self,zero_mul,mul_zero]
    exact ⟨le_rfl,mul_nonneg (P a) (by unfold errorFactor;positivity)⟩
  by_cases Z:f e=0
  · simp [excessCell,Z]
  have X:=G e E Z
  have d:0≤e-a:=by linarith
  have A:0<t/2:=by linarith
  have H:=energy_moment_bound 1 A (t:=t/2) (e:=e-a) le_rfl d
  have C:(e-a)*exp (-(t/2)*(e-a))≤2/t:=by
    simp only [pow_one,momentBound,Nat.factorial_one,Nat.cast_one] at H
    convert H using 1;field_simp
  have B:exp (-(t/2)*(e-a))≤exp (-(t/2)*δ):=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (by linarith))
  have I:(e-a)*exp (-t*(e-a))=
      ((e-a)*exp (-(t/2)*(e-a)))*exp (-(t/2)*(e-a)):=by
    rw [mul_assoc,←exp_add];congr 2;ring
  constructor
  · exact mul_nonneg (P e) (mul_nonneg d (exp_pos _).le)
  · unfold excessCell errorFactor
    rw [I]
    apply mul_le_mul_of_nonneg_left _ (P e)
    exact mul_le_mul C B (exp_pos _).le (by positivity)

theorem actual_effective_gap_error (f:ℝ→ℝ)(P:∀e,0≤f e)(F:Summable fun e=>‖f e‖)
    (L:∀e<0,f e=0)(a δ:ℝ)(A:0<f a)(D:0<δ)
    (G:∀e,e≠a→f e≠0→a+δ≤e){t:ℝ}(T:0<t):
    effectiveEnergy f t-a≤(∑'e,f e)*errorFactor δ t/f a:=by
  have M:=moment_pos f P F L a A T
  have S0:=actual_moment_summable f F L 0 T
  have S1:=actual_moment_summable f F L 1 T
  have SS:Summable (fun e=>shiftedCell f a e t):=by
    simp_rw [shifted_cell_read];exact S0.mul_left _
  have SN:Summable (fun e=>excessCell f a e t):=by
    simp_rw [excess_cell_read];exact (S1.sub (S0.mul_left a)).mul_left _
  have Z:∀e,0≤shiftedCell f a e t:=fun e=>mul_nonneg (P e) (exp_pos _).le
  have R:∑'e,shiftedCell f a e t=exp (t*a)*moment f 0 t:=by
    simp_rw [shifted_cell_read,tsum_mul_left,moment]
  have Q:∑'e,excessCell f a e t=exp (t*a)*(moment f 1 t-a*moment f 0 t):=by
    simp_rw [excess_cell_read,tsum_mul_left]
    rw [S1.tsum_sub (S0.mul_left a),tsum_mul_left]
    rfl
  have J:f a≤∑'e,shiftedCell f a e t:=by
    simpa [shiftedCell] using SS.le_tsum a (fun e _=>Z e)
  have K0:Summable f:=by simpa only [Real.norm_of_nonneg (P _)] using F
  have K:∑'e,excessCell f a e t≤(∑'e,f e)*errorFactor δ t:=by
    rw [←tsum_mul_right]
    exact SN.tsum_le_tsum (fun e=>(excess_point_bound f P a δ D G T e).2) (K0.mul_right _)
  have NN:0≤∑'e,excessCell f a e t:=tsum_nonneg fun e=>(excess_point_bound f P a δ D G T e).1
  have V:effectiveEnergy f t-a=(∑'e,excessCell f a e t)/(∑'e,shiftedCell f a e t):=by
    rw [Q,R,mul_div_mul_left _ _ (exp_pos _).ne']
    unfold effectiveEnergy
    field_simp [M.ne']
  rw [V]
  exact (div_le_div_of_nonneg_left NN A J).trans (div_le_div_of_nonneg_right K A.le)

#print axioms excess_point_bound
#print axioms actual_effective_gap_error
end AdS5CFT4.SUSY.RadialSpectralInverse
