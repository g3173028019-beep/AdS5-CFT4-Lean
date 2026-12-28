import AdS5CFT4.SUSY.HooftLineHardLocalOperator
import AdS5CFT4.SUSY.HooftLineHardGeometry
/-! Actual linear combinations of the selected min-charge
radial and gradient vector modes. Since they share the same
helicity angular envelope, arbitrary real coefficients here
are again literal linear polynomials; no assumed spectral
basis/operator linearity is needed for these functions. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.HooftLine
def comboV(a b u φ:ℝ)(i:Fin 3):ℂ:=(a:ℂ)*radVector u φ i+(b:ℂ)*gradVector u φ i
def comboH(a b u φ:ℝ)(i:Fin 3):ℂ:=helicity (comboV a b u φ) i
lemma comboH_split(a b u φ:ℝ)(i:Fin 3):
 comboH a b u φ i=(a:ℂ)*radH u φ i+(b:ℂ)*gradH u φ i:=by
 fin_cases i <;>simp [comboH,comboV,helicity,radH,gradH] <;>ring
def comboPoly(a b:ℝ)(i:Fin 3):ℝ→ℝ→ℂ:=
 if i=0 then fullLin 1 1 (2*a) (-2*a+b)
 else if i=1 then fullLin 1 (-1) (2*a-b) 0
 else fullLin 1 0 a (-2*a+b)
lemma combo_poly_read(a b:ℝ){u:ℝ}(h:0<u)(k:u<1)(φ:ℝ)(i:Fin 3):
 comboH a b u φ i=comboPoly a b i u φ:=by
 rw [comboH_split,radH_read h k φ i,gradH_read h k φ i]
 fin_cases i <;>simp [comboPoly,radialPoly,gradientPoly,fullLin,linEnv] <;>push_cast <;>ring
theorem actual_combo_L2(a b:ℝ){u:ℝ}(h:0<u)(k:u<1)(φ:ℝ)(i:Fin 3):
 hardL2 1 (fun x y=>comboH a b x y i) u φ=
 ((11/4:ℂ)*a-b)*radH u φ i+(-2*(a:ℂ)+(7/4:ℂ)*b)*gradH u φ i:=by
 rw [hardL2_local 1 _ (comboPoly a b i) h k φ (fun x hx hk v=>combo_poly_read a b hx hk v i),
  radH_read h k φ i,gradH_read h k φ i]
 fin_cases i <;>simp [comboPoly,radialPoly,gradientPoly]
 all_goals rw [actual_lin_L2 _ _ _ _ h k]
 all_goals norm_num [linShift,fullLin,linEnv,shell,HooftLine.a,HooftLine.b]
 all_goals push_cast
 all_goals ring
lemma actual_dot_combo(a b:ℝ){u:ℝ}(h:0<u)(k:u<1)(φ:ℝ):
 dotN u φ (comboV a b u φ)=(a:ℂ)*lowest u:=by
 have E:dotN u φ (comboV a b u φ)=(a:ℂ)*dotN u φ (radVector u φ)+(b:ℂ)*dotN u φ (gradVector u φ):=by
  unfold dotN comboV
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring
 rw [E,actual_dot_rad h k φ,actual_dot_grad h k φ,mul_zero,add_zero]
lemma actual_cross_combo(a b:ℝ){u:ℝ}(h:0<u)(k:u<1)(φ:ℝ)(i:Fin 3):
 crossN u φ (comboV a b u φ) i= -(b:ℂ)*Complex.I*gradVector u φ i:=by
 have E:crossN u φ (comboV a b u φ) i=(a:ℂ)*crossN u φ (radVector u φ) i+(b:ℂ)*crossN u φ (gradVector u φ) i:=by
  unfold crossN comboV
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring
 rw [E,actual_cross_rad,actual_cross_grad h k φ i,mul_zero,zero_add]
 ring
-- Constant complex homogeneity of the literal scalar angular operator.
lemma hardL2_const_mul(p:ℤ)(c:ℂ)(f:ℝ→ℝ→ℂ)(u φ:ℝ):
 hardL2 p (fun x y=>c*f x y) u φ=c*hardL2 p f u φ:=by
 have D:∀A:ℝ,∀g:ℝ→ℂ,covφ A (fun x=>c*g x)=fun x=>c*covφ A g x:=by
  intro A g;funext x
  unfold covφ
  rw [deriv_const_mul_field]
  ring
 unfold hardL2
 simp_rw [deriv_const_mul_field,D]
 have E:(fun x=>(w x:ℂ)*(c*deriv (fun y=>f y φ) x))=fun x=>c*((w x:ℂ)*deriv (fun y=>f y φ) x):=by
  funext x;ring
 rw [E,deriv_const_mul_field]
 ring
#print axioms actual_combo_L2
#print axioms actual_dot_combo
#print axioms actual_cross_combo
#print axioms hardL2_const_mul
end AdS5CFT4.SUSY.HooftLine
