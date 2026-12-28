import AdS5CFT4.SUSY.SL2FiniteSpinTwoSpectrum
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Block
/-! Four real tracefree matrix probes demonstrate independence
of the actual four primary polynomials for every physical
rank N≥4. Zero-padding is a true matrix multiplication/trace
embedding, not an assumption about abstract trace structures. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
abbrev M4:=Matrix (Fin 4) (Fin 4) ℂ
def pad(M:ℕ)(A:M4):Mat (4+M) ℂ:=
 Matrix.reindex finSumFinEquiv finSumFinEquiv
   (Matrix.fromBlocks A (0:Matrix (Fin 4) (Fin M) ℂ) 0 0)
lemma pad_mul(M:ℕ)(A B:M4):pad M (A*B)=pad M A*pad M B:=by
 unfold pad
 change Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv _=
   Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv _*Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv _
 rw [←map_mul]
 congr 1
 simp [Matrix.fromBlocks_multiply]
lemma pad_trace(M:ℕ)(A:M4):trace (pad M A)=trace A:=by
 unfold pad
 rw [←show trace (Matrix.fromBlocks A (0:Matrix (Fin 4) (Fin M) ℂ) 0 0)=trace A from by simp]
 unfold Matrix.trace Matrix.diag
 simpa [Matrix.reindex_apply] using (Equiv.sum_comp finSumFinEquiv (fun i=>
   (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A (0:Matrix (Fin 4) (Fin M) ℂ) 0 0)) i i)).symm
def evMap{N:ℕ}(U:Fin 3→Mat N ℂ):Poly 3 N→+*ℂ:=
 MvPolynomial.eval (fun q=>U q.1 q.2.1 q.2.2)
lemma ev_Z{N:ℕ}(U:Fin 3→Mat N ℂ)(i:Fin 3):
 (Z (N:=N) i).map (evMap U)=U i:=by
 ext a b;simp [Z,evMap]
lemma ev_S{N:ℕ}(U:Fin 3→Mat N ℂ)(h:∀i,trace (U i)=0)(a:Fin 3):
 (S (N:=N) a).map (evMap U)=U a:=by
 have E:evMap U (trace (Z a))=trace (U a):=by rw [AddMonoidHom.map_trace,ev_Z]
 have ZR(i j:Fin N):evMap U (Z a i j)=U a i j:=by simp [Z,evMap]
 apply Matrix.ext
 intro i j
 change evMap U ((S a) i j)=U a i j
 simp only [S,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,ZR]
 by_cases T:i=j <;>simp [Matrix.one_apply,T,E,h]
lemma ev_t4{N:ℕ}(U:Fin 3→Mat N ℂ)(h:∀i,trace (U i)=0)(a b c d:Fin 3):
 evMap U (T4 N a b c d)=trace (U a*U b*U c*U d):=by
 unfold T4
 rw [AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,ev_S U h,ev_S U h,ev_S U h,ev_S U h]
 all_goals first | exact map_add _ _ _ | exact map_mul _ _ _ | exact map_zero _
lemma ev_t22{N:ℕ}(U:Fin 3→Mat N ℂ)(h:∀i,trace (U i)=0)(a b c d:Fin 3):
 evMap U (T22 N a b c d)=trace (U a*U b)*trace (U c*U d):=by
 unfold T22 T2
 rw [map_mul,AddMonoidHom.map_trace,AddMonoidHom.map_trace,Matrix.map_mul,Matrix.map_mul,ev_S U h,ev_S U h,ev_S U h,ev_S U h]
 all_goals first | exact map_add _ _ _ | exact map_mul _ _ _ | exact map_zero _
def probe(i:Fin 4)(a:Fin 3):M4:=
 ![![diagonal ![1,-1,0,0],0,diagonal ![1,-1,0,0]],
   ![diagonal ![1,2,-1,-2],0,diagonal ![1,-1,0,0]],
   ![diagonal ![1,-1,0,0],diagonal ![0,0,1,-1],0],
   ![diagonal ![1,-1,0,0],!![0,1,0,0;1,0,0,0;0,0,0,0;0,0,0,0],0]] i a
lemma probe_traceless(i:Fin 4)(a:Fin 3):trace (probe i a)=0:=by
 fin_cases i<;>fin_cases a<;>norm_num [probe,Matrix.trace,Matrix.diag,Fin.sum_univ_four]
def U(M:ℕ)(i:Fin 4)(a:Fin 3):Mat (4+M) ℂ:=pad M (probe i a)
lemma U_traceless(M:ℕ)(i:Fin 4)(a:Fin 3):trace (U M i a)=0:=by rw [U,pad_trace,probe_traceless]
def table:Matrix (Fin 4) (Fin 4) ℂ:=!![2,0,4,0;-7,0,-10,0;0,0,-4,4;-2,4,-4,4]
lemma probe_value(M:ℕ)(i j:Fin 4):
 evMap (U M i) (states (4+M) j)=table i j:=by
 fin_cases j<;>
  norm_num [states,P1,P2,P3,P4,SA,SB,SC,DA,DB,DC,map_sub]
 all_goals first | rw [ev_t4 _ (U_traceless _ _),ev_t4 _ (U_traceless _ _)] | rw [ev_t22 _ (U_traceless _ _),ev_t22 _ (U_traceless _ _)]
 all_goals simp only [U,←pad_mul,pad_trace]
 all_goals fin_cases i<;>norm_num [probe,table,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_four,Matrix.diagonal_apply]
theorem span_inj_padded(M:ℕ)(v:Fin 4→ℂ)(h:spanRead (4+M) v=0):v=0:=by
 have E(i:Fin 4):∑j:Fin 4,v j*table i j=0:=by
  have J:=congrArg (evMap (U M i)) h
  unfold spanRead at J
  have L(c:ℂ)(p:Poly 3 (4+M)):evMap (U M i) (c • p)=c*evMap (U M i) p:=by exact MvPolynomial.smul_eval _ _ _
  simpa only [map_sum,L,probe_value,map_zero] using J
 have A:=E 0
 have B:=E 1
 have C:=E 2
 have D:=E 3
 norm_num [table,Fin.sum_univ_four] at A B C D
 have A0:v 0=0:=by linear_combination -(5/4)*A-B/2
 have C0:v 2=0:=by linear_combination (7/8)*A+B/4
 have D0:v 3=0:=by linear_combination C/4+C0
 have B0:v 1=0:=by linear_combination D/4+A0/2+C0-D0
 funext i
 fin_cases i<;>assumption
theorem actual_four_independent{N:ℕ}(hN:4≤N)(v:Fin 4→ℂ)(h:spanRead N v=0):v=0:=by
 have E:N=4+(N-4):=by omega
 rw [E] at h
 exact span_inj_padded (N-4) v h
#print axioms probe_value
#print axioms actual_four_independent
end AdS5CFT4.SUSY.SL2Finite
