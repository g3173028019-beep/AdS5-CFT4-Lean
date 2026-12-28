import AdS5CFT4.Protected.GiantAllTraceNormalized
noncomputable section
namespace AdS5CFT4.Protected.GiantAllCut
open Finset MvPolynomial Exterior Matrix
open AdS5CFT4.Protected.TraceSplit (P tr)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_sum_left)
open AdS5CFT4.Protected.GiantHHL.Color (actual_center)
open scoped Classical BigOperators ComplexConjugate
variable {N:ℕ}
lemma iter_column(N J q:ℕ):centerIter q (column N (J+q))=C (fall N J q)*column N J:=by
 induction q with
 |zero=>simp [centerIter,fall]
 |succ q ih=>
   rw [iter_push,show J+(q+1)=J+q+1 by omega,actual_center,iter_nsmul,ih]
   have E:((N-(J+q):ℕ):ℂ)*fall N J q=fall N J (q+1):=by
     rw [show N-(J+q)=N-J-q by omega];simp only [fall,prod_range_succ];ring
   rw [nsmul_eq_mul,←map_natCast (C:ℂ→+*P N),←mul_assoc,←map_mul,E]
def wordCharge : List ℕ→ℕ
 | [] => 0
 | p::ps => p+1+wordCharge ps
def lightWord(N:ℕ):List ℕ→P N
 | [] => 1
 | p::ps => tr N (p+1)*lightWord N ps
/-- Literal multi-light trace insertion of any list of charges. -/
theorem actual_word_column(N J:ℕ)(ps:List ℕ):
 Gaussian.inner (lightWord N ps*column N J) (column N (J+wordCharge ps))=(-1:ℂ)^ps.sum*fNorm N (J+wordCharge ps):=by
 induction ps with
 |nil=>simp [lightWord,wordCharge,column_norm,fNorm]
 |cons p ps ih=>
   have E:J+wordCharge (p::ps)=(J+wordCharge ps)+(p+1):=by simp only [wordCharge];omega
   rw [E,lightWord,mul_assoc,actual_trace_adjoint,actual_closed_alt _ (column_alt N ((J+wordCharge ps)+(p+1))),scale_right,iter_column,scale_right,ih,List.sum_cons,pow_add,norm_factor N (J+wordCharge ps) (p+1)]
   ring
lemma column_zero(N:ℕ):column N 0=1:=by
 have H:=charpoly_column N 0 (Nat.zero_le N)
 simp only [Nat.sub_zero,pow_zero,one_mul] at H
 rw [←H]
 calc
  _ = (entries N).charpoly.coeff (entries N).charpoly.natDegree := congrArg ((entries N).charpoly.coeff) (show N=(entries N).charpoly.natDegree by simp)
  _ = 1 := (Matrix.charpoly_monic (entries N)).coeff_natDegree
lemma scale_left(c:ℂ)(F G:P N):Gaussian.inner (C c*F) G=conj c*Gaussian.inner F G:=by
 rw [←inner_conj G (C c*F),scale_right,map_mul,inner_conj]
def lightPacket{α:Type*}[Fintype α](N:ℕ)(w:α→List ℕ)(a:α→ℂ):P N:=∑i,C (a i)*lightWord N (w i)
theorem actual_packet_column{α:Type*}[Fintype α](N J q:ℕ)(w:α→List ℕ)(a:α→ℂ)(h:∀i,wordCharge (w i)=q):
 Gaussian.inner (lightPacket N w a*column N J) (column N (J+q))=fNorm N (J+q)*∑i,conj (a i)*(-1:ℂ)^(w i).sum:=by
 unfold lightPacket
 simp_rw [sum_mul,inner_sum_left,mul_assoc,scale_left]
 rw [mul_sum]
 apply sum_congr rfl;intro i _
 rw [←h i,actual_word_column];ring
/-- Universal light transfer: only its actual column Schur component at the original charge can contribute. -/
theorem actual_light_transfer{α:Type*}[Fintype α](N J q:ℕ)(w:α→List ℕ)(a:α→ℂ)(h:∀i,wordCharge (w i)=q):
 fNorm N q*Gaussian.inner (lightPacket N w a*column N J) (column N (J+q))=
 fNorm N (J+q)*Gaussian.inner (lightPacket N w a) (column N q):=by
 have Z:=actual_packet_column N 0 q w a h
 simp only [zero_add,column_zero,mul_one] at Z
 rw [actual_packet_column N J q w a h,Z];ring
#print axioms actual_word_column
#print axioms actual_packet_column
#print axioms actual_light_transfer
end AdS5CFT4.Protected.GiantAllCut
