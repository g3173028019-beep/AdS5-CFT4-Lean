import AdS5CFT4.Protected.FiniteColorTraceDeleteSlot
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open scoped Classical BigOperators
variable {F:Type*}[Fintype F]{N n:ℕ}
def deleteSlotPerm(a:Fin (n+1))(s:P (n+1)):P n:=deleteFixedPerm a (centerCutPerm a s) (center_cut_fixed a s)
def deletedTrace(N:ℕ)(f:Fin (n+1)→F)(a:Fin (n+1))(s:P (n+1)):PolyF F N:=traceLiteral (N:=N) (f∘a.succAbove) (deleteSlotPerm a s)
def centerLowCutTerm(f:Fin (n+1)→F)(a:Fin (n+1))(s:P (n+1))(u:Coloring N (n+1)):PolyF F N:=if u a=u (s a) then wordLiteral f s u (univ.erase a) else 0
lemma center_diagonal_nonzero(hN:0<N)(g:F):centerDiagonal N g≠0:=by
 intro Z
 have J:eval (fun _:F×Fin N×Fin N=>(1:ℂ)) (centerDiagonal N g)=(N:ℂ):=by simp [centerDiagonal]
 rw [Z,map_zero] at J
 exact (show (N:ℂ)≠0 by exact_mod_cast hN.ne') J.symm
lemma actual_center_low_cut_factor(f:Fin (n+1)→F)(a:Fin (n+1))(s:P (n+1)):
 (∑u:Coloring N (n+1),centerLowCutTerm f a s u)*centerDiagonal N (f a)=∑u:Coloring N (n+1),centerCutTerm f a s u:=by
 rw [sum_mul];apply sum_congr rfl;intro u _
 unfold centerLowCutTerm centerCutTerm
 by_cases H:u a=u (s a) <;> simp [H]
theorem actual_center_deleted_measure(hN:0<N)(f:Fin (n+1)→F)(a:Fin (n+1))(s:P (n+1)):
 (∑u:Coloring N (n+1),centerLowCutTerm f a s u)=if s a=a then (N:PolyF F N)*deletedTrace N f a s else deletedTrace N f a s:=by
 have C0:=actual_center_low_cut_factor (N:=N) f a s
 have T:traceLiteral (N:=N) f (centerCutPerm a s)=deletedTrace N f a s*centerDiagonal N (f a):=actual_fixed_slot_factor f a (centerCutPerm a s) (center_cut_fixed a s)
 have nz:=center_diagonal_nonzero hN (f a)
 by_cases H:s a=a
 · rw [if_pos H]
   apply mul_right_cancel₀ nz
   rw [C0,actual_center_fixed_cut hN f a s H]
   have S:centerCutPerm a s=s:=by apply Equiv.ext;intro i;simp [centerCutPerm,H,Equiv.Perm.mul_apply]
   have J:traceLiteral (N:=N) f s=deletedTrace N f a s*centerDiagonal N (f a):=(congrArg (traceLiteral (N:=N) f) S.symm).trans T
   rw [J,mul_assoc]
 · rw [if_neg H]
   apply mul_right_cancel₀ nz
   rw [C0,actual_center_nonfixed_cut f a s H,T]
#print axioms actual_center_low_cut_factor
#print axioms actual_center_deleted_measure
end AdS5CFT4.Protected.MultiFlavorJM
