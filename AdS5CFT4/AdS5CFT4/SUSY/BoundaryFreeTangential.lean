import AdS5CFT4.SUSY.BoundaryFreeScalar
/-! Actual free Neumann boundary scalar Green coefficient and
tangential derivatives in three dimensions. The cross derivative
of two endpoints has the opposite sign to the relative Hessian.
All moments used later in the improved stress Wick calculation
are derived from this actual boundary kernel. -/
noncomputable section
open Real BigOperators Matrix
namespace AdS5CFT4.SUSY.BoundaryFree
def norm3(q:Fin 3→ℝ):ℝ:=∑i:Fin 3,q i^2
def norm3Update(q:Fin 3→ℝ)(i:Fin 3)(t:ℝ):ℝ:=norm3 q-q i^2+t^2
lemma actual_norm3_update(q:Fin 3→ℝ)(i:Fin 3)(t:ℝ):
 norm3 (Function.update q i t)=norm3Update q i t:=by
 unfold norm3Update norm3
 have E:∀j:Fin 3,(Function.update q i t j)^2=q j^2+(if j=i then t^2-q i^2 else 0):=by
  intro j;by_cases h:j=i
  · subst j;simp
  · simp [Function.update,h]
 simp only [E,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
 ring
lemma norm3_derivative(q:Fin 3→ℝ)(i:Fin 3):
 HasDerivAt (fun t=>norm3 (Function.update q i t)) (2*q i) (q i):=by
 have E:(fun t=>norm3 (Function.update q i t))=norm3Update q i:=funext (actual_norm3_update q i)
 rw [E]
 convert (hasDerivAt_const (q i) (norm3 q-q i^2)).add (hasDerivAt_pow 2 (q i)) using 1
 <;> first | rfl | norm_num [norm3Update]
def gN(q:Fin 3→ℝ):ℝ:=2*c4/norm3 q
def gGrad(q:Fin 3→ℝ)(i:Fin 3):ℝ:= -4*c4*q i/(norm3 q)^2
def gHess(q:Fin 3→ℝ)(i j:Fin 3):ℝ:=
 -4*c4*(if i=j then 1 else 0)/(norm3 q)^2+16*c4*q i*q j/(norm3 q)^3
theorem actual_gN_source(q:Fin 3→ℝ)(h:0<norm3 q):
 image 1 (norm3 q) 0 0=gN q:=by
 rw [actual_boundary_N h,gN,c4]
 field_simp [Real.pi_ne_zero,h.ne'] <;>ring
theorem actual_gGrad(q:Fin 3→ℝ)(h:norm3 q≠0)(i:Fin 3):
 HasDerivAt (fun t=>gN (Function.update q i t)) (gGrad q i) (q i):=by
 have H:=(hasDerivAt_const (q i) (2*c4)).div (norm3_derivative q i) (by simpa using h)
 convert H using 1
 · rfl
 · unfold gGrad
   rw [Function.update_eq_self]
   ring
lemma actual_coord_deriv(q:Fin 3→ℝ)(i j:Fin 3):
 HasDerivAt (fun t=>Function.update q j t i) (if i=j then 1 else 0) (q j):=by
 by_cases h:i=j
 · subst i
   rw [if_pos rfl]
   convert hasDerivAt_id (q j) using 1
   funext t;simp
 · simpa [Function.update,h] using hasDerivAt_const (q j) (q i)
theorem actual_gHess(q:Fin 3→ℝ)(h:norm3 q≠0)(i j:Fin 3):
 HasDerivAt (fun t=>gGrad (Function.update q j t) i) (gHess q i j) (q j):=by
 have H:=((actual_coord_deriv q i j).const_mul (-4*c4)).div ((norm3_derivative q j).pow 2) (by simpa using pow_ne_zero 2 h)
 convert H using 1
 · rfl
 · unfold gHess
   simp only [Function.update_eq_self,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
   field_simp [h] <;>ring
def gLap(q:Fin 3→ℝ):ℝ:=4*c4/(norm3 q)^2
theorem actual_lap_trace(q:Fin 3→ℝ)(h:norm3 q≠0):
 (∑i:Fin 3,gHess q i i)=gLap q:=by
 unfold gHess gLap
 simp only [if_true,mul_one,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
 have E:(∑i:Fin 3,16*c4*q i*q i/norm3 q^3)=16*c4/(norm3 q)^3*norm3 q:=by
  unfold norm3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring
 rw [E];field_simp [h] <;>ring
def gLapGrad(q:Fin 3→ℝ)(i:Fin 3):ℝ:= -16*c4*q i/(norm3 q)^3
def gLapHess(q:Fin 3→ℝ)(i j:Fin 3):ℝ:=
 -16*c4*(if i=j then 1 else 0)/(norm3 q)^3+96*c4*q i*q j/(norm3 q)^4
theorem actual_gLapGrad(q:Fin 3→ℝ)(h:norm3 q≠0)(i:Fin 3):
 HasDerivAt (fun t=>gLap (Function.update q i t)) (gLapGrad q i) (q i):=by
 have H:=(hasDerivAt_const (q i) (4*c4)).div ((norm3_derivative q i).pow 2) (by simpa using pow_ne_zero 2 h)
 convert H using 1
 · rfl
 · unfold gLapGrad
   simp only [Function.update_eq_self,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
   field_simp [h] <;>ring
theorem actual_gLapHess(q:Fin 3→ℝ)(h:norm3 q≠0)(i j:Fin 3):
 HasDerivAt (fun t=>gLapGrad (Function.update q j t) i) (gLapHess q i j) (q j):=by
 have H:=((actual_coord_deriv q i j).const_mul (-16*c4)).div ((norm3_derivative q j).pow 3) (by simpa using pow_ne_zero 3 h)
 convert H using 1
 · rfl
 · unfold gLapHess
   simp only [Function.update_eq_self,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
   field_simp [h] <;>ring
def gLapLap(q:Fin 3→ℝ):ℝ:=48*c4/(norm3 q)^3
theorem actual_laplap_trace(q:Fin 3→ℝ)(h:norm3 q≠0):
 (∑i:Fin 3,gLapHess q i i)=gLapLap q:=by
 unfold gLapHess gLapLap
 simp only [if_true,mul_one,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
 have E:(∑i:Fin 3,96*c4*q i*q i/norm3 q^4)=96*c4/(norm3 q)^4*norm3 q:=by
  unfold norm3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring
 rw [E];field_simp [h] <;>ring
#print axioms actual_gN_source
#print axioms actual_gGrad
#print axioms actual_gHess
#print axioms actual_lap_trace
#print axioms actual_gLapGrad
#print axioms actual_gLapHess
#print axioms actual_laplap_trace
end AdS5CFT4.SUSY.BoundaryFree
