import AdS5CFT4.SUSY.BoundaryFreeTangential
import AdS5CFT4.SUSY.HooftLineDisplacementMinimal
/-! Genuine Cartesian derivatives of the inverse-radius
monopole scalar. Reuse the already checked coordinate-update
norm derivative. This fixes the original improved stress
linearized source, rather than dropping its derivative term. -/
noncomputable section
open Real BigOperators
namespace AdS5CFT4.SUSY.HooftLine
open BoundaryFree (norm3 norm3_derivative actual_coord_deriv)
def radius(q:Fin 3→ℝ):ℝ:=sqrt (norm3 q)
def invRad(q:Fin 3→ℝ):ℝ:=1/radius q
lemma radius_pos(q:Fin 3→ℝ)(h:0<norm3 q):0<radius q:=sqrt_pos.2 h
lemma radius_sq(q:Fin 3→ℝ)(h:0<norm3 q):radius q^2=norm3 q:=sq_sqrt h.le
theorem actual_radius_deriv(q:Fin 3→ℝ)(h:0<norm3 q)(i:Fin 3):
 HasDerivAt (fun t=>radius (Function.update q i t)) (q i/radius q) (q i):=by
 have H:=(norm3_derivative q i).sqrt (by simpa using h.ne')
 convert H using 1
 · rfl
 · rw [Function.update_eq_self]
   change _=2*q i/(2*radius q)
   field_simp [(radius_pos q h).ne'] <;>ring
def invGrad(q:Fin 3→ℝ)(i:Fin 3):ℝ:=-q i/radius q^3
def invHess(q:Fin 3→ℝ)(i j:Fin 3):ℝ:=
 -kr3 i j/radius q^3+3*q i*q j/radius q^5
theorem actual_inv_grad(q:Fin 3→ℝ)(h:0<norm3 q)(i:Fin 3):
 HasDerivAt (fun t=>invRad (Function.update q i t)) (invGrad q i) (q i):=by
 have H:=(hasDerivAt_const (q i) (1:ℝ)).div (actual_radius_deriv q h i) (by simpa using (radius_pos q h).ne')
 convert H using 1
 · rfl
 · unfold invGrad
   rw [Function.update_eq_self]
   field_simp [(radius_pos q h).ne'] <;>ring
theorem actual_inv_hess(q:Fin 3→ℝ)(h:0<norm3 q)(i j:Fin 3):
 HasDerivAt (fun t=>invGrad (Function.update q j t) i) (invHess q i j) (q j):=by
 have H:=((actual_coord_deriv q i j).neg).div ((actual_radius_deriv q h j).pow 3)
  (by simpa using pow_ne_zero 3 (radius_pos q h).ne')
 convert H using 1
 · rfl
 · unfold invHess kr3
   simp only [Pi.neg_apply,Function.update_eq_self,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,Nat.cast_ofNat]
   field_simp [(radius_pos q h).ne'] <;>ring
def affine(A:ℝ)(S q:Fin 3→ℝ):ℝ:=A+dot3 S q
lemma actual_affine_deriv(A:ℝ)(S q:Fin 3→ℝ)(i:Fin 3):
 HasDerivAt (fun t=>affine A S (Function.update q i t)) (S i) (q i):=by
 have E:∀j:Fin 3,HasDerivAt (fun t=>S j*Function.update q i t j) (S j*(if j=i then 1 else 0)) (q i):=by
  intro j;exact (actual_coord_deriv q j i).const_mul _
 have H:HasDerivAt (fun t=>∑j:Fin 3,S j*Function.update q i t j)
  (∑j:Fin 3,S j*(if j=i then 1 else 0)) (q i):=by
   apply HasDerivAt.fun_sum;intro j _;exact E j
 convert H.const_add A using 1
 · rfl
 · simp [mul_ite,Finset.sum_ite_eq']
def improveProfile(b A:ℝ)(S q:Fin 3→ℝ):ℝ:=b*affine A S q*invRad q
def improveGrad(b A:ℝ)(S q:Fin 3→ℝ)(i:Fin 3):ℝ:=
 b*(S i*invRad q+affine A S q*invGrad q i)
def improveHess(b A:ℝ)(S q:Fin 3→ℝ)(i j:Fin 3):ℝ:=
 b*(S i*invGrad q j+S j*invGrad q i+affine A S q*invHess q i j)
theorem actual_improve_grad(b A:ℝ)(S q:Fin 3→ℝ)(h:0<norm3 q)(i:Fin 3):
 HasDerivAt (fun t=>improveProfile b A S (Function.update q i t)) (improveGrad b A S q i) (q i):=by
 have H:=((actual_affine_deriv A S q i).mul (actual_inv_grad q h i)).const_mul b
 convert H using 1
 · funext t;unfold improveProfile;change _=b*(affine A S (Function.update q i t)*invRad (Function.update q i t));ring
 · unfold improveGrad
   rw [Function.update_eq_self]
theorem actual_improve_hess(b A:ℝ)(S q:Fin 3→ℝ)(h:0<norm3 q)(i j:Fin 3):
 HasDerivAt (fun t=>improveGrad b A S (Function.update q j t) i) (improveHess b A S q i j) (q j):=by
 have H:=(((actual_inv_grad q h j).const_mul (S i)).add
  ((actual_affine_deriv A S q j).mul (actual_inv_hess q h i j))).const_mul b
 convert H using 1
 · rfl
 · unfold improveHess
   rw [Function.update_eq_self];ring
#print axioms actual_radius_deriv
#print axioms actual_inv_hess
#print axioms actual_improve_grad
#print axioms actual_improve_hess
end AdS5CFT4.SUSY.HooftLine
