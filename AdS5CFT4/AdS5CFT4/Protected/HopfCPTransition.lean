import AdS5CFT4.Protected.HopfCPMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Complex tangent chart transition [z₁:z₂:1]→[1:w₂:w₀]
on z₁≠0. On the CP¹ equator its actual complex Jacobian
determinant has odd winding −3. The explicit failure of a
continuous periodic square root is a concrete spin obstruction;
the standard spin^c/U(2) tangent determinant criterion is a
separate topological identification, not a construction of
principal Spin bundles here. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Complex Real Matrix Set

def transition(z w:ℂ):Fin 2→ℂ:=![z⁻¹,w/z]
def transitionJac(z w:ℂ):Matrix (Fin 2) (Fin 2) ℂ:=!![-(z^2)⁻¹,0; -w/z^2, z⁻¹]
lemma transition_z(z w:ℂ)(hz:z≠0)(i:Fin 2):HasDerivAt (fun t:ℂ=>transition t w i) (transitionJac z w i 0) z:=by
  fin_cases i
  · simpa [transition,transitionJac] using hasDerivAt_inv hz
  · simpa [transition,transitionJac] using (hasDerivAt_const z w).fun_div (hasDerivAt_id z) hz
lemma transition_w(z w:ℂ)(hz:z≠0)(i:Fin 2):HasDerivAt (fun t:ℂ=>transition z t i) (transitionJac z w i 1) w:=by
  fin_cases i
  · simpa [transition,transitionJac] using hasDerivAt_const w z⁻¹
  · simpa [transition,transitionJac] using (hasDerivAt_id w).div_const z

theorem actual_transition_det(z w:ℂ)(hz:z≠0):(transitionJac z w).det= -(z^3)⁻¹:=by
  rw [Matrix.det_fin_two]
  simp [transitionJac];field_simp [hz] <;> ring

def equator(t:ℝ):ℂ:=Complex.exp ((t:ℂ)*Complex.I)
def detLoop(t:ℝ):ℂ:= -Complex.exp ((-3*(t:ℂ))*Complex.I)
def liftedBranch(t:ℝ):ℂ:=Complex.I*Complex.exp ((-3*(t:ℂ)/2)*Complex.I)
lemma true_equator_det(t:ℝ):(transitionJac (equator t) 0).det=detLoop t:=by
  unfold equator detLoop
  rw [actual_transition_det _ _ (Complex.exp_ne_zero _)]
  rw [←Complex.exp_natCast_mul,←Complex.exp_neg]
  congr 2
  push_cast;ring
lemma branch_sq(t:ℝ):liftedBranch t^2=detLoop t:=by
  unfold liftedBranch detLoop
  rw [mul_pow,Complex.I_sq,←Complex.exp_natCast_mul,neg_one_mul]
  congr 2
  push_cast;ring
lemma branch_nonzero(t:ℝ):liftedBranch t≠0:=mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
lemma branch_start:liftedBranch 0=Complex.I:=by simp [liftedBranch]
lemma branch_end:liftedBranch (2*π)=-Complex.I:=by
  unfold liftedBranch
  push_cast
  rw [show -3*(2*(π:ℂ))/2*Complex.I=-((π:ℂ)*Complex.I)-((2:ℂ)*π*Complex.I) by ring,
    Complex.exp_sub,Complex.exp_neg,Complex.exp_pi_mul_I,Complex.exp_two_pi_mul_I]
  norm_num
lemma liftedBranch_cont:Continuous liftedBranch:=by unfold liftedBranch;fun_prop

def ratio(f:ℝ→ℂ)(t:ℝ):ℂ:=f t/liftedBranch t
lemma ratio_sign(f:ℝ→ℂ)(hf:∀t,f t^2=detLoop t)(t:ℝ):ratio f t=1∨ratio f t= -1:=by
  have N:ratio f t^2=1:=by
    unfold ratio;rw [div_pow,hf,←branch_sq];field_simp [branch_nonzero t]
  have E:(ratio f t-1)*(ratio f t+1)=0:=by linear_combination N
  rcases mul_eq_zero.mp E with H|H
  · exact Or.inl (sub_eq_zero.mp H)
  · exact Or.inr (eq_neg_of_add_eq_zero_left H)

theorem no_periodic_square_root:
    ¬∃f:ℝ→ℂ,Continuous f ∧ f (2*π)=f 0 ∧ ∀t,f t^2=detLoop t:=by
  rintro ⟨f,hC,hP,hF⟩
  have R:Continuous (fun t=>(ratio f t).re):=(Complex.continuous_re.comp (hC.div liftedBranch_cont branch_nonzero))
  have E:ratio f (2*π)= -ratio f 0:=by unfold ratio;rw [branch_start,branch_end,hP];ring
  have S:∀t,(ratio f t).re=1∨(ratio f t).re= -1:=by
    intro t;rcases ratio_sign f hF t with H|H <;>simp [H]
  have M:0∈uIcc (ratio f 0).re (ratio f (2*π)).re:=by
    rw [E,Complex.neg_re]
    rcases S 0 with H|H <;>simp [H,uIcc,mem_Icc] <;>norm_num
  have H:=intermediate_value_uIcc (a:=(0:ℝ)) (b:=2*π) R.continuousOn M
  obtain ⟨t,_,ht⟩:=H
  rcases S t with h|h <;>linarith
#print axioms actual_transition_det
#print axioms true_equator_det
#print axioms no_periodic_square_root
end AdS5CFT4.Protected.HopfT
