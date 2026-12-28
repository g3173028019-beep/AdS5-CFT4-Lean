import AdS5CFT4.SUSY.HooftLineHardPolarized
/-! Actual scalar-gauge dot and magnetic gyromagnetic cross
product on the explicit p=1 low-shell vector seeds. This is an
independent computation of the operator mixing, not use of
the literature's Wigner coefficient table. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.HooftLine
def dotN(u φ:ℝ)(v:Fin 3→ℂ):ℂ:=∑i:Fin 3,(n u φ i:ℂ)*v i
def crossN(u φ:ℝ)(v:Fin 3→ℂ)(i:Fin 3):ℂ:=∑j:Fin 3,(crossMat (n u φ) i j:ℂ)*v j
theorem actual_dot_rad {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ):dotN u φ (radVector u φ)=lowest u:=by
 have E:=congrArg Complex.ofReal (radius_dot h k φ)
 unfold dot3 at E
 push_cast at E
 unfold dotN radVector
 simp only [←mul_assoc,←Finset.sum_mul,E,one_mul]
theorem actual_dot_grad {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ):dotN u φ (gradVector u φ)=0:=by
 have E:=congrArg Complex.ofReal (radial_u_orth h k φ)
 have F:=congrArg Complex.ofReal (radial_φ_orth u φ)
 unfold dot3 at E F
 push_cast at E F
 unfold dotN gradVector
 push_cast
 calc
  _=((w u:ℂ)*deriv lowest u)*(∑i:Fin 3,(n u φ i:ℂ)*(nu u φ i:ℂ))+
     (covφ (north 1 u) (fun _=>(lowest u:ℂ)) φ/(4*(w u:ℂ)))*(∑i:Fin 3,(n u φ i:ℂ)*(np u φ i:ℂ)):=by
      simp only [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _;ring
  _=_:=by rw [E,F];simp
theorem actual_cross_rad(u φ:ℝ)(i:Fin 3):crossN u φ (radVector u φ) i=0:=by
 fin_cases i <;>simp [crossN,radVector,crossMat,Fin.sum_univ_three] <;>ring
theorem actual_cross_grad {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ)(i:Fin 3):
 crossN u φ (gradVector u φ) i= -Complex.I*gradVector u φ i:=by
 rw [actual_grad_explicit h k]
 have E:(sqrt u:ℂ)^2=(u:ℂ):=by exact_mod_cast sq_sqrt h.le
 have F:(lowest u:ℂ)^2=1-(u:ℂ):=by exact_mod_cast sq_sqrt (sub_pos.mpr k).le
 have R:sqrt (w u)=sqrt u*lowest u:=by rw [w,Real.sqrt_mul h.le];rfl
 have T:(sin φ:ℂ)^2+(cos φ:ℂ)^2=1:=by exact_mod_cast Real.sin_sq_add_cos_sq φ
 fin_cases i <;>simp [crossN,gradExplicit,crossMat,n,ρ,Fin.sum_univ_three,R]
 all_goals push_cast
 all_goals ring_nf
 all_goals try rw [Complex.I_sq]
 all_goals try rw [E]
 all_goals try rw [F]
 all_goals try ring
 all_goals simp only [←Complex.ofReal_cos,←Complex.ofReal_sin]
 all_goals try ring
 all_goals linear_combination -(Complex.I*(u:ℂ)*(lowest u:ℂ))*T
theorem independent_seeds {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ)(a b:ℂ)
 (Z:∀i:Fin 3,a*radVector u φ i+b*gradVector u φ i=0):a=0∧b=0:=by
 have R:(lowest u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sqrt_pos.2 (sub_pos.mpr k)).ne'
 have S:∑i:Fin 3,(n u φ i:ℂ)*(a*radVector u φ i+b*gradVector u φ i)=0:=by simp [Z]
 have H:∑i:Fin 3,(n u φ i:ℂ)*(a*radVector u φ i+b*gradVector u φ i)=a*dotN u φ (radVector u φ)+b*dotN u φ (gradVector u φ):=by
  unfold dotN;simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring
 rw [H,actual_dot_rad h k φ,actual_dot_grad h k φ,mul_zero,add_zero] at S
 have A:a=0:=(mul_eq_zero.mp S).resolve_right R
 have T:=Z 2
 rw [A,zero_mul,zero_add,actual_grad_explicit h k] at T
 change b*((u*lowest u:ℝ):ℂ)=0 at T
 have Q:((u*lowest u:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (mul_pos h (sqrt_pos.2 (sub_pos.mpr k))).ne'
 exact ⟨A,(mul_eq_zero.mp T).resolve_right Q⟩
#print axioms actual_dot_rad
#print axioms actual_dot_grad
#print axioms actual_cross_rad
#print axioms actual_cross_grad
#print axioms independent_seeds
end AdS5CFT4.SUSY.HooftLine
