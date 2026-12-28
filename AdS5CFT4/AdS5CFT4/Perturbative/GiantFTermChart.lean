import Mathlib

/-! Strong-coupling one-virtual-particle F-term chart of
arXiv:0801.3671 §3, eqs.(3.1)–(3.4) and App.B. The actual
mirror real energy q labels the upper unit semicircle, excluding
its endpoints; no branch contour deformation has been assumed.
Physical input: leading strong on-shell and SU(2|2)^2 matrix
elements in that source, not the full quantum S matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantFTerm
open Complex Finset
set_option backward.isDefEq.respectTransparency false

def R(q:ℝ):ℝ:=Real.sqrt (1+q^2)
def x(q:ℝ):ℂ:=((q:ℂ)+I)/(R q:ℂ)
def X(c s:ℝ):ℂ:=(c:ℂ)+(s:ℂ)*I
def Y(c s:ℝ):ℂ:=(c:ℂ)-(s:ℂ)*I

theorem R_pos(q:ℝ):0<R q:=Real.sqrt_pos.2 (by positivity)
theorem R_sq(q:ℝ):R q^2=1+q^2:=Real.sq_sqrt (by positivity)
theorem R_nonzero(q:ℝ):(R q:ℂ)≠0:=by exact_mod_cast (R_pos q).ne'

theorem x_parts(q:ℝ):(x q).re=q/R q ∧ (x q).im=1/R q:=by
  simp [x,Complex.div_re,Complex.div_im]
  have H:=R_pos q
  field_simp [H.ne']

theorem x_norm(q:ℝ):normSq (x q)=1:=by
  rw [x,normSq_div,normSq_ofReal]
  have E:normSq ((q:ℂ)+I)=1+q^2:=by simp [normSq_apply];ring
  rw [E,←pow_two,R_sq,div_self (by positivity)]

theorem x_ne(q:ℝ):x q≠0:=by
  intro H
  have E:=x_norm q
  rw [H] at E
  norm_num at E

theorem unit_chart_minus(q:ℝ):x q^2-1=2*I*x q/(R q:ℂ):=by
  have H:=congrArg (fun u:ℝ=>(u:ℂ)) (R_sq q)
  push_cast at H
  unfold x
  field_simp [R_nonzero q]
  linear_combination -H-Complex.I_sq

theorem unit_chart_plus(q:ℝ):x q^2+1=2*(q:ℂ)*x q/(R q:ℂ):=by
  have H:=congrArg (fun u:ℝ=>(u:ℂ)) (R_sq q)
  push_cast at H
  unfold x
  field_simp [R_nonzero q]
  linear_combination H+Complex.I_sq

theorem on_shell_chart(q:ℝ):
    I*(x q^2+1)/(x q^2-1)=(q:ℂ) ∧
     x q/(x q^2-1)=-(I*(R q:ℂ))/2:=by
  have N:x q^2-1≠0:=by rw [unit_chart_minus];exact div_ne_zero (mul_ne_zero (by norm_num) (x_ne q)) (R_nonzero q)
  constructor
  · apply (div_eq_iff N).2
    rw [unit_chart_minus,unit_chart_plus]
    ring
  · apply (div_eq_iff N).2
    rw [unit_chart_minus]
    have E:-(I*(R q:ℂ))/2*(2*I*x q/(R q:ℂ))=x q:=by
      field_simp [R_nonzero q]
      rw [Complex.I_sq];ring
    exact E.symm

theorem velocity_factor(q c:ℝ):
    1-(x q^2+1)/(2*x q)*(c:ℂ)=(1-q/R q*c:ℝ):=by
  rw [unit_chart_plus]
  push_cast
  field_simp [x_ne q,R_nonzero q] <;>ring

theorem physical_pair(c s:ℝ)(H:c^2+s^2=1):
    X c s*Y c s=1:=by
  have T:=congrArg (fun u:ℝ=>(u:ℂ)) H
  push_cast at T
  unfold X Y
  linear_combination T-(s:ℂ)^2*Complex.I_sq

def a1(q c s:ℝ):ℂ:=X c s*(x q-Y c s)/(x q-X c s)
def amp1(q c s:ℝ)(b:Fin 4):ℂ:=if b.val<2 then a1 q c s else 1
def parity(b:Fin 4):ℂ:=if b.val<2 then 1 else -1
def tracePair(q c s:ℝ):ℂ:=
  ∑ b:Fin 4,∑ d:Fin 4,parity b*parity d*(amp1 q c s b*amp1 q c s d-1)

theorem actual_graded_trace(q c s:ℝ):
    tracePair q c s=(2*a1 q c s-2)^2:=by
  unfold tracePair amp1 parity
  simp [Fin.sum_univ_succ] <;> ring

theorem actual_amp_simplified(q c s:ℝ)(H:c^2+s^2=1)(N:x q≠X c s):
    2*a1 q c s-2=2*(X c s-1)*(x q+1)/(x q-X c s):=by
  unfold a1
  have E:=physical_pair c s H
  field_simp [sub_ne_zero.mpr N]
  linear_combination -E

#print axioms on_shell_chart
#print axioms actual_graded_trace
#print axioms actual_amp_simplified
end AdS5CFT4.Perturbative.GiantFTerm
