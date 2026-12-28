import AdS5CFT4.SUSY.AnalyticFifthOdd
import AdS5CFT4.SUSY.AnalyticWardDegrees
/-! A genuine nonzero degree-four exterior candidate annihilated
by the actual leading 32 odd directions at five points. It is
pure λ and therefore has true bonus weight +4. This is a
linearized Ward result and obstruction to applying the former
four-point nilpotent-absence argument; full nonlinear even and
odd Ward completion and correlator dynamical coefficient are
not inferred.
-/
noncomputable section
namespace AdS5CFT4.SUSY.AnalyticWard.Five
open AnalyticWard BigOperators
variable {R:Type*}[Field R][CharZero R]
section Algebra
variable {J:Type*}[Fintype J][DecidableEq J][LinearOrder J]
lemma contract_ι_mul(v w:OddVec R J)(e:Grass R J):
 directionalContract v (ExteriorAlgebra.ι R w*e)=
 (∑i:J,v i*w i) • e-ExteriorAlgebra.ι R w*directionalContract v e:=by
 unfold directionalContract
 simp only [pick_mul_gen,smul_sub,Finset.sum_sub_distrib,smul_smul]
 rw [←Finset.sum_smul]
 simp only [mul_smul_comm,Finset.mul_sum]
lemma contract_one(v:OddVec R J):directionalContract v (1:Grass R J)=0:=by
 unfold directionalContract
 have H:∀i:J,pick (R:=R) i (1:Grass R J)=0:=fun i=>CliffordAlgebra.contractLeft_one _ _
 simp [H]
theorem contract_wedge_zero(v:OddVec R J)(n:ℕ)(w:Fin n→OddVec R J)
 (h:∀j,∑i:J,v i*w j i=0):directionalContract v (ExteriorAlgebra.ιMulti R n w)=0:=by
 induction n with
 | zero =>simpa using contract_one v
 | succ n ih =>
   rw [ExteriorAlgebra.ιMulti_succ_apply,contract_ι_mul,h 0,zero_smul]
   have E:directionalContract v (ExteriorAlgebra.ιMulti R n (Matrix.vecTail w))=0:=
     ih _ (fun j=>h j.succ)
   rw [E,mul_zero,sub_zero]
lemma pick_one_aux(i:J):pick (R:=R) i (1:Grass R J)=0:=CliffordAlgebra.contractLeft_one _ _
lemma pick_ι_aux(i:J)(v:OddVec R J):pick i (ExteriorAlgebra.ι R v)=v i • (1:Grass R J):=by
 simpa [pick_one_aux] using pick_mul_gen i v (1:Grass R J)
lemma wedge_homogeneous(n:ℕ)(v:Fin n→OddVec R J):homogeneous n (ExteriorAlgebra.ιMulti R n v):=
 homogeneous_of_euler (euler_wedge n v)
end Algebra
def topStandard:Grass R (Fin 4):=ExteriorAlgebra.ιMulti R 4 (fun k=>Pi.single k 1)
theorem standard_nonzero:topStandard (R:=R)≠0:=by
 have E:pick 3 (pick 2 (pick 1 (pick 0 (topStandard (R:=R)))))=(1:Grass R (Fin 4)):=by
  unfold topStandard
  simp only [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,Matrix.vecTail]
  norm_num [pick_mul_gen,pick_one_aux,pick_ι_aux,Pi.single_apply]
 intro H
 rw [H,map_zero,map_zero,map_zero,map_zero] at E
 exact zero_ne_one E
def candidate(x y:Points R)(X Y:M2 R):Grass R I5:=ExteriorAlgebra.ιMulti R 4 (lamForm x y X Y)
theorem candidate_nonzero(x y:Points R)(X Y:M2 R):candidate x y X Y≠0:=by
 intro H
 have E:=congrArg (ExteriorAlgebra.map (projectLast (R:=R))) H
 rw [candidate,ExteriorAlgebra.map_apply_ιMulti,map_zero] at E
 have F:(projectLast (R:=R)) ∘ lamForm x y X Y=fun k=>Pi.single k 1:=
  funext (fifth_unit_read x y X Y)
 rw [F] at E
 exact standard_nonzero E
theorem true_lambda4_leading(x y:Points R)(X Y:M2 R)(h:(orbitMatrix x y).det≠0)
 (u:Params R×Params R):
 directionalContract (orbitAll x y X Y u) (candidate x y X Y)=0:=by
 apply contract_wedge_zero
 exact fun k=>true_annihilator x y X Y h u k
theorem true_degree_four(x y:Points R)(X Y:M2 R):homogeneous 4 (candidate x y X Y):=by
 exact wedge_homogeneous 4 (lamForm x y X Y)
def bonus5(z:R)(i:I5):R:=if (enum5 i).1 then z⁻¹ else z
lemma scale_form(x y:Points R)(X Y:M2 R)(z:R)(k:Fin 4):
 diagonalScale (bonus5 z) (lamForm x y X Y k)=z • lamForm x y X Y k:=by
 funext i
 change bonus5 z i*lamForm x y X Y k i=z*lamForm x y X Y k i
 rcases E:enum5 i with ⟨b,p⟩
 cases b
 · simp [bonus5,E]
 · have H:code true p=i:=by apply enum5.injective;simp [code,E]
   rw [←H,pure_lambda_support]
   simp
theorem actual_bonus_weight(x y:Points R)(X Y:M2 R)(z:R):
 phase (bonus5 z) (candidate x y X Y)=z^4 • candidate x y X Y:=by
 unfold candidate phase
 rw [ExteriorAlgebra.map_apply_ιMulti]
 have E:(diagonalScale (bonus5 z)) ∘ lamForm x y X Y=fun k=>z • lamForm x y X Y k:=
  funext (scale_form x y X Y z)
 rw [E,AlternatingMap.map_smul_univ]
 simp
#print axioms standard_nonzero
#print axioms candidate_nonzero
#print axioms true_lambda4_leading
#print axioms true_degree_four
#print axioms actual_bonus_weight
end AdS5CFT4.SUSY.AnalyticWard.Five
