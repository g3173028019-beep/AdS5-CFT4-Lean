import AdS5CFT4.Protected.L5BKSLongSource
import AdS5CFT4.Protected.L5BKSSingleCutRows
import AdS5CFT4.Protected.BKSActualOneLoopBinding
import AdS5CFT4.Protected.FiniteColorScalarCenterCommute
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2)
open AdS5CFT4.Protected.HoloTrace (center obs word center_trace single_obs)
open AdS5CFT4.Perturbative.HolomorphicFterm (letter)
open scoped Classical BigOperators
variable {N:ℕ}
def l5CenteredWord(N:ℕ)(w:List (Fin 2)):Mat N (Poly 2 N):=(w.map (S (N:=N))).prod
lemma center_letter_to_S(a:Fin 2):((center (F:=Fin 2) N).toRingHom.mapMatrix (letter (ι:=Fin N) a))=S a:=by
 apply Matrix.ext;intro i j
 change center N (X (a,i,j))=(S a) i j
 rw [center,aeval_X]
 have T:(obs [a]:Poly 2 N)=trace (Z a):=by rw [single_obs];rfl
 rw [T]
 by_cases h:i=j <;>simp [S,Z,ic,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,h,one_div,smul_eq_mul]
lemma center_word_to_S(w:List (Fin 2)):
 (center (F:=Fin 2) N).toRingHom.mapMatrix (word w)=l5CenteredWord N w:=by
 induction w with
 |nil=>simp [word,l5CenteredWord]
 |cons a w ih=>rw [word,map_mul,center_letter_to_S,ih];rfl
lemma center_obs_to_S(w:List (Fin 2)):center N (obs w:Poly 2 N)=trace (l5CenteredWord N w):=by
 unfold obs
 change (center (F:=Fin 2) N).toRingHom (trace (word w))=_
 rw [map_trace_ring,center_word_to_S]
lemma trace_l5_long{R:Type*}[CommRing R](X Y:Mat N R):
 trace (X*br X Y*br X Y)=trace (X*X*Y*X*Y)-trace (X*X*X*Y*Y):=by
 have E:X*br X Y*br X Y=X*X*Y*X*Y-X*X*Y*Y*X-X*Y*X*X*Y+X*Y*X*Y*X:=by unfold br;noncomm_ring
 rw [E]
 simp only [Matrix.trace_add,Matrix.trace_sub]
 have A:trace (X*X*Y*Y*X)=trace (X*X*X*Y*Y):=by rw [Matrix.trace_mul_comm (X*X*Y*Y) X];simp only [Matrix.mul_assoc]
 have B:trace (X*Y*X*X*Y)=trace (X*X*Y*X*Y):=by
   have T:X*Y*X*X*Y=(X*Y)*(X*X*Y):=by simp only [Matrix.mul_assoc]
   rw [T,Matrix.trace_mul_comm];simp only [Matrix.mul_assoc]
 have C:trace (X*Y*X*Y*X)=trace (X*X*Y*X*Y):=by rw [Matrix.trace_mul_comm (X*Y*X*Y) X];simp only [Matrix.mul_assoc]
 rw [A,B,C];ring
lemma actual_center_Kraw(N:ℕ):center N (L5Cut.Kraw:Poly 2 N)=length5Long N:=by
 rw [L5Cut.Kraw,map_sub,center_obs_to_S,center_obs_to_S]
 simp only [L5Cut.wA,L5Cut.wB,l5CenteredWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Matrix.mul_one,length5Long]
 simpa only [Matrix.mul_assoc] using (trace_l5_long (S (N:=N) (0:Fin 2)) (S 1)).symm
theorem actual_l5_D2_eigen(hN:0<N):D2 0 1 (length5Long N)=8*(N:Poly 2 N)*length5Long N:=by
 rw [actual_BKS_D2_H,←actual_center_Kraw,AdS5CFT4.Protected.MultiFlavorJM.actual_center_Hhol_commute hN]
 have E:=L5Cut.actual_cut_long (ι:=Fin N) (center (F:=Fin 2) N).toRingHom (fun f=>center_trace hN.ne' f)
 rw [Fintype.card_fin] at E
 change center N (AdS5CFT4.Perturbative.HolomorphicFterm.H (L5Cut.Kraw:Poly 2 N))=4*(N:Poly 2 N)*center N L5Cut.Kraw at E
 rw [E,actual_center_Kraw]
 ring
#print axioms actual_center_Kraw
#print axioms actual_l5_D2_eigen
end AdS5CFT4.Protected.TwoLoopBPS
