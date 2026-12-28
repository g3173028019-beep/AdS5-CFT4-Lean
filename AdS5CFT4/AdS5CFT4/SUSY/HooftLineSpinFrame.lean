import AdS5CFT4.SUSY.HooftLineAngularSource
/-! Actual charged-spinor polar frame on the unit transverse S².
The scale a=√w is fixed by the previously measured embedded metric,
and omega_12=−(1−2u)dφ is the torsion-free connection of this frame.
All calculations at 0<u<1; global polar spin chart is patched separately. -/
noncomputable section
open Matrix Real
namespace AdS5CFT4.SUSY.HooftLine
def spinA(u:ℝ):ℝ:=sqrt (w u)
def spinB(u:ℝ):ℝ:=(1-2*u)/(4*spinA u)
def spinC(p m u:ℝ):ℝ:=(m-p*u)/(2*spinA u)
lemma spinA_pos {u:ℝ}(h:0<u)(k:u<1):0<spinA u:=sqrt_pos.2 (wpos h k)
lemma spinA_sq {u:ℝ}(h:0<u)(k:u<1):spinA u^2=w u:=sq_sqrt (wpos h k).le
lemma spinA_deriv {u:ℝ}(h:0<u)(k:u<1):HasDerivAt spinA (2*spinB u) u:=by
 unfold spinB spinA
 convert (w_derivative u).sqrt (wpos h k).ne' using 1
 all_goals (field_simp [(sqrt_pos.2 (wpos h k)).ne'] <;> ring)
def polarFrame(u:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![1/spinA u,0;0,2*spinA u]
def polarInverse(u:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![spinA u,0;0,1/(2*spinA u)]
theorem actual_polar_metric {u:ℝ}(h:0<u)(k:u<1)(φ:ℝ):
 (polarFrame u)ᵀ*polarFrame u=sphereGram u φ:=by
 ext i j
 fin_cases i <;>fin_cases j <;>
 simp [polarFrame,sphereGram,Matrix.mul_apply,Fin.sum_univ_two,
  metric_u h k,metric_φ h k,tangent_orth,dot_symm (np u φ) (nu u φ)]
 · rw [←spinA_sq h k];ring
 · rw [←spinA_sq h k];ring
theorem actual_inverse_polar {u:ℝ}(h:0<u)(k:u<1):
 polarFrame u*polarInverse u=1:=by
 ext i j
 fin_cases i <;>fin_cases j <;>
 simp [polarFrame,polarInverse,Matrix.mul_apply,Fin.sum_univ_two,(spinA_pos h k).ne'] <;>field_simp [(spinA_pos h k).ne']
def omega12(u:ℝ):Fin 2→ℝ:=![0,-(1-2*u)]
def wedge2(v y:Fin 2→ℝ):ℝ:=v 0*y 1-v 1*y 0
theorem actual_polar_torsion {u:ℝ}(h:0<u)(k:u<1):
 deriv (fun x=>polarFrame x 0 1) u+wedge2 (omega12 u) (polarFrame u 1)=0 ∧
 deriv (fun x=>polarFrame x 1 1) u+wedge2 (fun i=>-omega12 u i) (polarFrame u 0)=0:=by
 constructor
 · simp [polarFrame,omega12,wedge2]
 · change deriv (fun x=>2*spinA x) u+wedge2 (fun i => -omega12 u i) (polarFrame u 0)=0
   rw [((spinA_deriv h k).const_mul 2).deriv]
   simp [polarFrame,omega12,wedge2,spinB]
   ring
#print axioms actual_polar_metric
#print axioms actual_inverse_polar
#print axioms actual_polar_torsion
end AdS5CFT4.SUSY.HooftLine
