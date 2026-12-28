import AdS5CFT4.Protected.BKSRankTwoRadialLap
import AdS5CFT4.Protected.L5TracefreeAdjoint
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.HoloTrace (center obs word actual_center_left)
open AdS5CFT4.Perturbative.HolomorphicFterm (letter)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right inner_conj)
open scoped Classical BigOperators ComplexConjugate
def rank2RawABC:Fin 3→Poly 2 2:=![obs [0,0],obs [0,1],obs [1,1]]
def rank2RawPull:InvPoly→ₐ[ℂ]Poly 2 2:=aeval rank2RawABC
lemma rank2RawPull_X(r:Fin 3):rank2RawPull (X r)=rank2RawABC r:=by simp [rank2RawPull]
theorem actual_rank2_raw_center(F:InvPoly):center (F:=Fin 2) 2 (rank2RawPull F)=invPull 2 F:=by
 have E:(center (F:=Fin 2) 2).comp rank2RawPull=invPull 2:=by
   apply MvPolynomial.algHom_ext
   intro r
   fin_cases r <;>simp [rank2RawPull,rank2RawABC,invPull,invCoord,center_obs_to_S,l5CenteredWord,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_two]
 exact congrArg (fun f:InvPoly→ₐ[ℂ]Poly 2 2=>f F) E
lemma rank2_rawQuad_sum(a:Fin 2):(obs [a,a]:Poly 2 2)=∑i:Fin 2,∑j:Fin 2,X (a,i,j)*X (a,j,i):=by simp [obs,word,letter,Matrix.trace,Matrix.diag,Matrix.mul_apply]
theorem actual_rank2_rawLap_adjoint(a:Fin 2)(F G:Poly 2 2):Gaussian.inner ((obs [a,a]:Poly 2 2)*F) G=Gaussian.inner F (invRawLap a G):=by
 rw [rank2_rawQuad_sum,invRawLap]
 simp only [sum_mul,inner_sum_left,inner_sum_right]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 rw [mul_assoc,actual_adjoint,actual_adjoint]
def rank2InvGram(F G:InvPoly):ℂ:=Gaussian.inner (invPull 2 F) (invPull 2 G)
theorem actual_rank2_radLapX_adjoint(F G:InvPoly):rank2InvGram (X 0*F) G=rank2InvGram F (invRadLapX G):=by
 unfold rank2InvGram
 rw [←actual_rank2_raw_center (X 0*F),←actual_rank2_raw_center G,←actual_center_left (by decide:2≠0),actual_rank2_raw_center G,map_mul,rank2RawPull_X]
 change Gaussian.inner ((obs [0,0]:Poly 2 2)*rank2RawPull F) (invPull 2 G)=_
 rw [actual_rank2_rawLap_adjoint,actual_rank2_radLapX,←actual_rank2_raw_center (invRadLapX G),actual_center_left (by decide:2≠0),actual_rank2_raw_center,actual_rank2_raw_center]
theorem actual_rank2_radLapY_adjoint(F G:InvPoly):rank2InvGram (X 2*F) G=rank2InvGram F (invRadLapY G):=by
 unfold rank2InvGram
 rw [←actual_rank2_raw_center (X 2*F),←actual_rank2_raw_center G,←actual_center_left (by decide:2≠0),actual_rank2_raw_center G,map_mul,rank2RawPull_X]
 change Gaussian.inner ((obs [1,1]:Poly 2 2)*rank2RawPull F) (invPull 2 G)=_
 rw [actual_rank2_rawLap_adjoint,actual_rank2_radLapY,←actual_rank2_raw_center (invRadLapY G),actual_center_left (by decide:2≠0),actual_rank2_raw_center,actual_rank2_raw_center]
lemma rank2_Gram_scaleR(c:ℂ)(F G:InvPoly):rank2InvGram F (C c*G)=c*rank2InvGram F G:=by unfold rank2InvGram;rw [map_mul,invPull_C,inner_const_mul_actual_right]
lemma rank2_Gram_conj(F G:InvPoly):conj (rank2InvGram F G)=rank2InvGram G F:=inner_conj _ _
lemma rank2_Gram_one:rank2InvGram 1 1=1:=by simp [rank2InvGram,Gaussian.inner_coeff,Gaussian.multiplicity]
#print axioms actual_rank2_raw_center
#print axioms actual_rank2_radLapX_adjoint
#print axioms actual_rank2_radLapY_adjoint
end AdS5CFT4.Protected.TwoLoopBPS
