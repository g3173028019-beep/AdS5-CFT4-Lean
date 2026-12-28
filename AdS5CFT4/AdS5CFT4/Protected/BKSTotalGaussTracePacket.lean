import AdS5CFT4.Protected.BKSTotalGaussMatrix
import AdS5CFT4.Protected.BKSActualOneLoopBinding
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
lemma gauss_trace(u v:Fin N)(A:Mat N (Poly 2 N)):totalGauss u v (trace A)=trace (gaussMat u v A):=by simp only [Matrix.trace,Matrix.diag,gaussMat,totalGauss_sum]
lemma totalGauss_C(u v:Fin N)(c:ℂ):totalGauss u v (C c:Poly 2 N)=0:=by simp [totalGauss,literalColorL]
lemma totalGauss_trace_Z(a:Fin 2)(u v:Fin N):totalGauss u v (trace (Z (N:=N) a))=0:=by rw [gauss_trace,actual_gaussMat_Z,trace_br_zero]
lemma gaussMat_sub(u v:Fin N)(A B:Mat N (Poly 2 N)):gaussMat u v (A-B)=gaussMat u v A-gaussMat u v B:=by apply Matrix.ext;intro i j;simp [gaussMat,totalGauss_sub]
lemma gaussMat_scalar_center(a:Fin 2)(u v:Fin N):gaussMat u v ((ic 2 N*trace (Z a))•(1:Mat N (Poly 2 N)))=0:=by
 apply Matrix.ext;intro i j
 by_cases h:i=j <;>simp [gaussMat,Matrix.smul_apply,Matrix.one_apply,h,smul_eq_mul,totalGauss_zero,totalGauss_product,ic,totalGauss_C,totalGauss_trace_Z]
theorem actual_gaussMat_S(a:Fin 2)(u v:Fin N):gaussMat u v (S a)=br (E (u,v)) (S a):=by
 calc
  _=gaussMat u v (Z a)-gaussMat u v ((ic 2 N*trace (Z a))•1):=by unfold S;rw [gaussMat_sub]
  _=br (E (u,v)) (Z a):=by rw [gaussMat_scalar_center,sub_zero,actual_gaussMat_Z]
  _=_:=(bks_br_center_right (E (u,v)) a).symm
def gaugeLetter(centered:Bool)(a:Fin 2):Mat N (Poly 2 N):=if centered then S a else Z a
def gaugeWord(N:ℕ)(centered:Bool)(w:List (Fin 2)):Mat N (Poly 2 N):=(w.map (gaugeLetter centered)).prod
def gaugeTrace(N:ℕ)(centered:Bool)(w:List (Fin 2)):Poly 2 N:=trace (gaugeWord N centered w)
lemma gaussMat_letter(centered:Bool)(a:Fin 2)(u v:Fin N):gaussMat u v (gaugeLetter centered a)=br (E (u,v)) (gaugeLetter centered a):=by cases centered <;>simp [gaugeLetter,actual_gaussMat_Z,actual_gaussMat_S]
lemma gaussMat_word(centered:Bool)(w:List (Fin 2))(u v:Fin N):gaussMat u v (gaugeWord N centered w)=br (E (u,v)) (gaugeWord N centered w):=by
 induction w with
 |nil=>simp [gaugeWord,gaussMat_one,br]
 |cons a w ih=>
   simp only [gaugeWord,List.map_cons,List.prod_cons] at ih ⊢
   rw [gaussMat_mul,gaussMat_letter,ih]
   unfold br;noncomm_ring
theorem actual_gauss_trace_word(centered:Bool)(w:List (Fin 2))(u v:Fin N):totalGauss u v (gaugeTrace N centered w)=0:=by rw [gaugeTrace,gauss_trace,gaussMat_word,trace_br_zero]
def gaugeMultiTrace(N:ℕ)(centered:Bool)(w:List (List (Fin 2))):Poly 2 N:=(w.map (gaugeTrace N centered)).prod
theorem actual_gauss_multitrace(centered:Bool)(w:List (List (Fin 2)))(u v:Fin N):totalGauss u v (gaugeMultiTrace N centered w)=0:=by
 induction w with
 |nil=>simp [gaugeMultiTrace,totalGauss_one]
 |cons a w ih=>simp only [gaugeMultiTrace,List.map_cons,List.prod_cons] at ih ⊢;rw [totalGauss_product,actual_gauss_trace_word,ih,zero_mul,mul_zero,add_zero]
theorem actual_gauss_trace_packet{ι:Type*}[Fintype ι](b:Bool)(c:ι→ℂ)(words:ι→List (List (Fin 2)))(u v:Fin N):
 totalGauss u v (∑i:ι,C (c i)*gaugeMultiTrace N b (words i))=0:=by
 rw [totalGauss_sum];simp only [totalGauss_product,totalGauss_C,actual_gauss_multitrace,zero_mul,mul_zero,add_zero,sum_const_zero]
#print axioms actual_gauss_trace_word
#print axioms actual_gauss_trace_packet
end AdS5CFT4.Protected.TwoLoopBPS
