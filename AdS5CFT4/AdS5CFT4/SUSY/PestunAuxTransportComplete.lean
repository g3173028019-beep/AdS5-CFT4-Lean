import AdS5CFT4.SUSY.PestunAuxTransportBilinear
/-! The transported completeness condition (2.28) using
the actual gamma-vector bilinear at the new point.
This verifies the correction of the auxiliary frame
at nonzero polar angle, not only its north limit.
The time component is 1 by the real rotor's norm;
the original Lorentzian tilde time block contributes
+I to the covariant completeness tensor. -/
noncomputable section
open Matrix BigOperators Finset
namespace AdS5CFT4.SUSY.PestunLocal
open AdS5CFT4.SUSY.PestunS4 (X4 sqNorm)

lemma component_sum(y:X4):
 ∑j:Fin 9,component y j • gam j=slash y:=by
 change ∑j:Fin (4+5),component y j • gam j=_
 rw [Fin.sum_univ_add]
 unfold slash
 have E(i:Fin 4):component y (i.castAdd 5)=y i:=by simp [component]
 have F(i:Fin 5):component y (i.natAdd 4)=0:=by simp [component]
 simp [E,F,world]
lemma velocity_sum(y:X4)(c s:ℝ)(H:c^2+s^2*sqNorm y=1):
 ∑j:Fin 9,bil (gam j) (rotor y c s *ᵥ north) (rotor y c s *ᵥ north) • gam j =
 -(c^2-s^2*sqNorm y) • gam 8+(2*c*s) • slash y:=by
 simp_rw [actual_rotated_velocity y c s H]
 have E(j:Fin 9):(if j=8 then -(c^2-s^2*sqNorm y) else 2*c*s*component y j)=
  (if j=8 then -(c^2-s^2*sqNorm y) else 0)+2*c*s*component y j:=by
  by_cases J:j=8
  · subst j;norm_num [component]
  · simp [J]
 simp_rw [E,add_smul,sum_add_distrib,←smul_smul (2*c*s)]
 rw [←smul_sum,component_sum]
 simp [ite_smul]
lemma outer_transport(S:M)(u:V):
 Matrix.vecMulVec (S *ᵥ u) (S *ᵥ u)=S*Matrix.vecMulVec u u*Sᵀ:=by
 rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]
theorem actual_transported_completeness(y:X4)(c s:ℝ)(H:c^2+s^2*sqNorm y=1):
 Matrix.vecMulVec (rotor y c s *ᵥ north) (rotor y c s *ᵥ north)+
  ∑i:Fin 7,Matrix.vecMulVec (rotor y c s *ᵥ nu0 i) (rotor y c s *ᵥ nu0 i)=
 (1/2:ℝ) • ((1:M)+
  ∑j:Fin 9,bil (gam j) (rotor y c s *ᵥ north) (rotor y c s *ᵥ north) • gam j):=by
 simp_rw [outer_transport]
 rw [←Finset.sum_mul,←Finset.mul_sum,←add_mul,←mul_add,actual_north_completeness]
 rw [velocity_sum y c s H]
 simp only [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_one]
 rw [(actual_rotor_orth y c s H).2,actual_inverse_gamma9]
 module
#print axioms velocity_sum
#print axioms actual_transported_completeness
end AdS5CFT4.SUSY.PestunLocal
