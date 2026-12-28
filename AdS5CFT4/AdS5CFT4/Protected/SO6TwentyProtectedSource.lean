import AdS5CFT4.Protected.SO6TwentyDoubleRows
import AdS5CFT4.Protected.SO6TwentySmallRank
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι] {n:ℕ}
/-- Six times the actual traceless flavor quadrupole Tr Phi_s Phi_t. -/
def scaledQ20(s t:F):P ι:=6*T s t-(if s=t then K else 0)
def sourceQ20(s r:F):P ι:=(∑t:F,scaledQ20 s t^2)-(∑t:F,scaledQ20 r t^2)
lemma source_term20(s t:F):
 (scaledQ20 s t:P ι)^2=36*(T s t*T s t)+(if s=t then -12*(T s s*K)+K^2 else 0):=by
 by_cases H:s=t
 · subst t;simp [scaledQ20] <;> ring
 · simp [scaledQ20,H] <;> ring
lemma source_identity20(s r:F):sourceQ20 (ι:=ι) s r=36*(partE s-partE r)-12*(partC s-partC r):=by
 unfold sourceQ20 partE partC
 simp_rw [source_term20,Finset.sum_add_distrib,←Finset.mul_sum]
 simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
 ring
lemma full_nat20(n:ℕ)(f:P ι):fullVertex ((n:P ι)*f)=(n:P ι)*fullVertex f:=by
 induction n with
 | zero=>
   have h:=full_add (0:P ι) 0
   simp only [zero_add] at h
   simp only [Nat.cast_zero,zero_mul]
   linear_combination -h
 | succ n ih=>rw [Nat.cast_succ,add_mul,one_mul,full_add,ih];ring
/-- Actual one-loop original scalar operator on the 20′ projected O₂×O₂ local source. -/
theorem protected_source20(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s r:F):φ (fullVertex (sourceQ20 s r))=0:=by
 rw [source_identity20,Hsub20]
 rw [show fullVertex (36*(partE s-partE r):P ι)=36*fullVertex (partE s-partE r) from full_nat20 36 _,show fullVertex (12*(partC s-partC r):P ι)=12*fullVertex (partC s-partC r) from full_nat20 12 _]
 simp only [map_sub,map_mul,map_ofNat,twenty_E φ T₀,twenty_C φ T₀]
 ring
/-- Physical unscaled traceless symmetric flavor tensor in actual matrix entries. -/
def qPhys20(φ:P ι→+*ℂ)(s t:F):ℂ:=φ (T s t)-(if s=t then φ K/6 else 0)
lemma q_scale20(φ:P ι→+*ℂ)(s t:F):φ (scaledQ20 s t)=6*qPhys20 φ s t:=by
 by_cases H:s=t <;> simp [scaledQ20,qPhys20,H,map_ofNat] <;> ring
theorem genuine_projected_O2_square(φ:P ι→+*ℂ)(s r:F):
 φ (sourceQ20 s r)=36*((∑t:F,qPhys20 φ s t^2)-(∑t:F,qPhys20 φ r t^2)):=by
 unfold sourceQ20
 simp_rw [map_sub,map_sum,map_pow,q_scale20,mul_pow]
 norm_num [←Finset.mul_sum] <;>ring
/-- Literal polynomial evaluation at arbitrary complex field matrices. -/
def evalField20(data:F→Matrix ι ι ℂ):P ι→+*ℂ:=MvPolynomial.eval (fun e=>data e.1 e.2.1 e.2.2)
lemma eval_oneField20(data:F→Matrix ι ι ℂ)(s:F):evalField20 data (field s).trace=(data s).trace:=by
 simp [evalField20,field,Matrix.trace,Matrix.diag]
lemma eval_pair20(data:F→Matrix ι ι ℂ)(s t:F):evalField20 data (T s t)=(data s*data t).trace:=by
 simp [evalField20,T,tr,word,field,Matrix.trace,Matrix.diag,Matrix.mul_apply]
lemma eval_partC20(data:SmallRank.Fields n)(s:F):evalField20 data (partC s)=SmallRank.c20 data s:=by
 unfold partC K SmallRank.c20
 simp_rw [map_mul,map_sum,eval_pair20,Finset.mul_sum]
lemma eval_partE20(data:SmallRank.Fields n)(s:F):evalField20 data (partE s)=SmallRank.e20 data s:=by
 unfold partE SmallRank.e20
 simp_rw [map_sum,map_mul,eval_pair20,pow_two]
/-- A nonzero actual SU(2) tracefree quadrupole source, with vanishing D2 image. -/
theorem source_witness20:∃φ:P (Fin 2)→+*ℂ,(∀s:F,φ (field s).trace=0)∧φ (sourceQ20 0 1)=96∧φ (fullVertex (sourceQ20 0 1))=0:=by
 let data:=SmallRank.test20 SmallRank.x2 0
 have h:∀s:F,(evalField20 data) (field s).trace=0:=by
  intro s;rw [eval_oneField20];exact SmallRank.test20_trace _ _ SmallRank.trace_x2 (by simp) s
 refine ⟨evalField20 data,h,?_,protected_source20 _ h 0 1⟩
 rw [source_identity20]
 simp only [map_sub,map_mul,map_ofNat,eval_partC20,eval_partE20]
 change 36*SmallRank.twE (SmallRank.test20 SmallRank.x2 0)-12*SmallRank.twC (SmallRank.test20 SmallRank.x2 0)=96
 rw [SmallRank.tw_wit21.1,SmallRank.tw_wit21.2]
 norm_num
#print axioms genuine_projected_O2_square
#print axioms protected_source20
#print axioms source_witness20
end AdS5CFT4.Protected.SixSinglet
