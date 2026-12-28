import AdS5CFT4.Protected.TwoLoopBPSLiteralGradientNormalization
import AdS5CFT4.Protected.TwoLoopBPSProjectedExpansion
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (joinEight)
open scoped Classical BigOperators
variable {N:ℕ}
lemma diag_unit_sum:
 (∑f:Ix N,(if f.1=f.2 then (1:ℂ) else 0)•E (d f))=(1:Mat N ℂ):=by
 have H(f:Ix N):trace (E f*(1:Mat N ℂ))=if f.1=f.2 then 1 else 0:=by
   rw [Matrix.trace_mul_comm,traceE];simp [Matrix.one_apply,eq_comm]
 simpa only [H] using dualRead (1:Mat N ℂ)
lemma join_diag_zero(B C U V:Mat N ℂ):
 (∑f:Ix N,(if f.1=f.2 then (1:ℂ) else 0)*joinEight (E (d f)) B C U V)=0:=by
 calc
  _=joinFirstLinear B C U V (∑f:Ix N,(if f.1=f.2 then (1:ℂ) else 0)•E (d f)):=by
   rw [map_sum];apply sum_congr rfl;intro f _;rw [map_smul];rfl
  _=_:=by rw [diag_unit_sum];exact join_first_one B C U V
theorem actual_projector_row(B C U V:Mat N ℂ)(e:Ix N):
 (∑f:Ix N,literalColorProj e.1 e.2 f.1 f.2*joinEight (E (d f)) B C U V)=joinEight (E (d e)) B C U V:=by
 have H(f:Ix N):(if e.1=f.1∧e.2=f.2 then (1:ℂ) else 0)=if e=f then 1 else 0:=by
   by_cases h:e=f
   · subst f;simp
   · have D:¬(e.1=f.1∧e.2=f.2):=fun q=>h (Prod.ext q.1 q.2)
     simp [D,h]
 unfold literalColorProj
 simp_rw [sub_mul,H];rw [sum_sub_distrib]
 have A:(∑f:Ix N,(if e=f then (1:ℂ) else 0)*joinEight (E (d f)) B C U V)=joinEight (E (d e)) B C U V:=by simp [ite_mul,eq_comm]
 rw [A]
 have Z:(∑f:Ix N,(if e.1=e.2∧f.1=f.2 then (N:ℂ)⁻¹ else 0)*joinEight (E (d f)) B C U V)=0:=by
   by_cases h:e.1=e.2
   · simp only [h,true_and]
     have E(f:Ix N):((if f.1=f.2 then (N:ℂ)⁻¹ else 0)*joinEight (E (d f)) B C U V)=(N:ℂ)⁻¹*((if f.1=f.2 then (1:ℂ) else 0)*joinEight (E (d f)) B C U V):=by split_ifs <;>simp
     simp_rw [E,←mul_sum,join_diag_zero,mul_zero]
   · simp [h]
 rw [Z,sub_zero]
#print axioms actual_projector_row
end AdS5CFT4.Protected.TwoLoopBPS
