import AdS5CFT4.SUSY.CompactMixedSupertrace
import AdS5CFT4.SUSY.CompactMixedLengthEigenbasis
/-! Exact finite measured basis-coordinate trace. This avoids
instance unfolding in the direct submodule trace wrapper and
uses literal matrices of the already constructed physical maps. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency true

theorem matrix_supertrace_cancels {m:Type*}[Fintype m][DecidableEq m]
    (P S T A:Matrix m m ℂ)(l:ℂ)(hl:l≠0)
    (hST:S*T+T*S=l • 1)(hp:T*P+P*T=0)(ha:T*A=A*T):
    Matrix.trace (P*A)=0:=by
  have htp:T*P= -(P*T):=eq_neg_of_add_eq_zero_left hp
  have J:Matrix.trace (P*A*(S*T))= -Matrix.trace (P*A*(T*S)):=by
    calc
      _=Matrix.trace (T*(P*A*S)):=by rw [←mul_assoc,Matrix.trace_mul_comm]
      _=Matrix.trace ((T*P)*A*S):=by rw [mul_assoc,mul_assoc,mul_assoc]
      _=Matrix.trace (-(P*T)*A*S):=by rw [htp]
      _=Matrix.trace (-(P*(T*A)*S)):=by congr 1;noncomm_ring
      _=Matrix.trace (-(P*A*(T*S))):=by simp only [ha,mul_assoc]
      _=_:=Matrix.trace_neg _
  have E:Matrix.trace (P*A*(S*T+T*S))=0:=by rw [mul_add,Matrix.trace_add,J,neg_add_cancel]
  rw [hST,mul_smul_comm,mul_one,Matrix.trace_smul,smul_eq_mul] at E
  exact (mul_eq_zero.mp E).resolve_left hl

def physMatrix{N l:ℕ}(s:LengthSpectrum N l):
    Module.End ℂ (physicalCut N l)≃ₐ[ℂ]Matrix (Fin (physicalDim N l)) (Fin (physicalDim N l)) ℂ:=
  LinearMap.toMatrixAlgEquiv s.basis

lemma physMatrix_ST{N l:ℕ}(s:LengthSpectrum N l):
    physMatrix s (physicalS N l)*physMatrix s (physicalT N l)+
      physMatrix s (physicalT N l)*physMatrix s (physicalS N l)=(l:ℂ) • 1:=by
  have E:=congrArg (physMatrix s) (physical_ST N l)
  simpa only [map_add,map_mul,map_smul,map_one] using E
lemma physMatrix_TP{N l:ℕ}(s:LengthSpectrum N l):
    physMatrix s (physicalT N l)*physMatrix s (physicalParity N l)+
      physMatrix s (physicalParity N l)*physMatrix s (physicalT N l)=0:=by
  have E:=congrArg (physMatrix s) (physical_T_parity N l)
  simpa only [map_add,map_mul,map_zero] using E
lemma physMatrix_TA{N l:ℕ}(s:LengthSpectrum N l)(A:Module.End ℂ (physicalCut N l))(h:Commute (physicalT N l) A):
    physMatrix s (physicalT N l)*physMatrix s A=physMatrix s A*physMatrix s (physicalT N l):=by
  have E:=congrArg (physMatrix s) h.eq
  simpa only [map_mul] using E

theorem actual_length_matrix_supertrace{N l:ℕ}(hl:0<l)
    (s:LengthSpectrum N l)(A:Module.End ℂ (physicalCut N l))(ha:Commute (physicalT N l) A):
    Matrix.trace (physMatrix s (physicalParity N l)*physMatrix s A)=0:=
  matrix_supertrace_cancels _ _ _ _ _ (Nat.cast_ne_zero.mpr hl.ne')
    (physMatrix_ST s) (physMatrix_TP s) (physMatrix_TA s A ha)

#print axioms actual_length_matrix_supertrace
end AdS5CFT4.SUSY.CompactMixed
