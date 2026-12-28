import AdS5CFT4.SUSY.PestunAuxRotorAdjoint
/-! Source auxiliary equations 2.27 and 2.29 at the
transported point, for the corrected same-Spin(5)
transport of epsilon and all seven north auxiliary
vectors. All nine spatial γ directions are read
through literal rotor conjugation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PestunLocal
open AdS5CFT4.SUSY.PestunS4 (X4 sqNorm)

def bil(A:M)(u v:V):ℝ:=u ⬝ᵥ (A *ᵥ v)
lemma bil_add(A B:M)(u v:V):bil (A+B) u v=bil A u v+bil B u v:=by
 simp [bil,Matrix.add_mulVec,dotProduct_add]
lemma bil_sub(A B:M)(u v:V):bil (A-B) u v=bil A u v-bil B u v:=by
 simp [bil,Matrix.sub_mulVec,dotProduct_sub]
lemma bil_scale(t:ℝ)(A:M)(u v:V):bil (t•A) u v=t*bil A u v:=by
 simp [bil,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
lemma bil_transport(S A:M)(u v:V):
 bil A (S *ᵥ u) (S *ᵥ v)=bil (Sᵀ*A*S) u v:=by
 unfold bil
 calc
  _=bil (Sᵀ*A) u (S *ᵥ v):=by
   unfold bil
   rw [dotProduct_comm,←Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec]
  _=_:=by simp [bil,Matrix.mulVec_mulVec]
lemma bil_slash_zero(y:X4)(u v:V)(H:∀i:Fin 4,bil (gam (world i)) u v=0):
 bil (slash y) u v=0:=by
 unfold bil slash
 rw [Matrix.sum_mulVec,dotProduct_sum]
 simp only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
 change ∑i:Fin 4,y i*bil (gam (world i)) u v=0
 simp [H]
lemma bil_north(j:Fin 9):bil (gam j) north north=(if j=8 then -1 else 0):=by
 unfold bil north
 rw [actual_bottom_gamma]
 simp
lemma bil_cross(j:Fin 9)(i:Fin 7):bil (gam j) north (nu0 i)=0:=actual_aux_spatial_orth i j
lemma bil_aux(j:Fin 9)(i k:Fin 7):bil (gam j) (nu0 i) (nu0 k)=
 (if i=k then bil (gam j) north north else 0):=actual_aux_spatial_gram i k j
lemma bil_north_slash(y:X4):bil (slash y) north north=0:=by
 apply bil_slash_zero
 intro i
 rw [bil_north]
 have E:world i≠8:=by intro H;have E:=congrArg Fin.val H;change i.val=8 at E;omega
 simp [E]
lemma bil_cross_slash(y:X4)(i:Fin 7):bil (slash y) north (nu0 i)=0:=
 bil_slash_zero y north (nu0 i) (fun j=>bil_cross (world j) i)
lemma bil_aux_slash(y:X4)(i k:Fin 7):bil (slash y) (nu0 i) (nu0 k)=0:=by
 apply bil_slash_zero
 intro j;rw [bil_aux,bil_north]
 have E:world j≠8:=by intro H;have E:=congrArg Fin.val H;change j.val=8 at E;omega
 simp [E]
theorem actual_transported_cross(y:X4)(c s:ℝ)(H:c^2+s^2*sqNorm y=1)(j:Fin 9)(i:Fin 7):
 bil (gam j) (rotor y c s *ᵥ north) (rotor y c s *ᵥ nu0 i)=0:=by
 rw [bil_transport]
 by_cases J:j=8
 · subst j;rw [actual_rotor_gamma9];simp [bil_add,bil_scale,bil_cross,bil_cross_slash]
 · rw [actual_rotor_gamma y c s H j J]
   simp [bil_sub,bil_scale,bil_cross,bil_cross_slash]
theorem actual_transported_aux(y:X4)(c s:ℝ)(H:c^2+s^2*sqNorm y=1)(j:Fin 9)(i k:Fin 7):
 bil (gam j) (rotor y c s *ᵥ nu0 i) (rotor y c s *ᵥ nu0 k)=
 if i=k then bil (gam j) (rotor y c s *ᵥ north) (rotor y c s *ᵥ north) else 0:=by
 rw [bil_transport,bil_transport]
 by_cases J:j=8
 · subst j;rw [actual_rotor_gamma9]
   by_cases E:i=k <;>simp [E,bil_add,bil_scale,bil_north,bil_aux,bil_aux_slash,bil_north_slash]
 · rw [actual_rotor_gamma y c s H j J]
   by_cases E:i=k <;>simp [E,bil_sub,bil_scale,bil_aux,bil_aux_slash,bil_north_slash]
theorem actual_rotated_velocity(y:X4)(c s:ℝ)(H:c^2+s^2*sqNorm y=1)(j:Fin 9):
 bil (gam j) (rotor y c s *ᵥ north) (rotor y c s *ᵥ north)=
 if j=8 then -(c^2-s^2*sqNorm y) else 2*c*s*component y j:=by
 rw [bil_transport]
 by_cases J:j=8
 · subst j;rw [actual_rotor_gamma9]
   simp [bil_add,bil_scale,bil_north,bil_north_slash]
 · rw [actual_rotor_gamma y c s H j J]
   simp [J,bil_sub,bil_scale,bil_north,bil_north_slash]
#print axioms actual_transported_cross
#print axioms actual_transported_aux
#print axioms actual_rotated_velocity
end AdS5CFT4.SUSY.PestunLocal
