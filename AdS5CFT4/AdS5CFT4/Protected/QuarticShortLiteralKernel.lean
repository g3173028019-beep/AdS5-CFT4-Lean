import AdS5CFT4.Protected.QuarticShortHessianMeasure

/-! A common actual integral realization for any finite quartet of
short color indices of the (4,p,p) triangle. All implementations
use the same three original Gaussian matrices. The finite sum of
integrable coordinate products is the literal centered trace kernel,
with its A† and B placement retained pointwise. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset MeasureTheory
open scoped Classical ComplexConjugate
variable {N:ℕ}

structure FourSlots(N:ℕ) where
 a : Edge N
 b : Edge N
 c : Edge N
 d : Edge N

def quartetValue(z:Fin 3×Edge N→ℂ)(F G:P N)(s:FourSlots N):ℂ:=
 conj (eval z (quarticL s.a s.b F))*eval z (quarticR s.c s.d G)
def slotKernel(A B:Mat N)(s:FourSlots N):ℂ:=
 (conj (A s.a.1 s.a.2)*conj (A s.b.1 s.b.2))*(B s.c.1 s.c.2*B s.d.1 s.d.2)

def triLongL(z:Fin 3×Edge N→ℂ)(F:P N):ℂ:=conj (eval (fun e=>∑a∈triB,z (a,e)) F)
def triLongR(z:Fin 3×Edge N→ℂ)(G:P N):ℂ:=eval (fun e=>∑a∈triA,z (a,e)) G

theorem quartet_value_read(z:Fin 3×Edge N→ℂ)(F G:P N)(s:FourSlots N):
 quartetValue z F G s=slotKernel (triCenter z 0) (triCenter z 1) s*triLongL z F*triLongR z G:=by
 unfold quartetValue quarticL quarticR slotKernel triLongL triLongR
 simp only [map_mul,eval_triCenter,eval_multiSpread]
 ring

def sumQuartets{ι:Type*}[Fintype ι](S:ι→FourSlots N)(F G:P N):ℂ:=
 ∑i:ι,quartetPair (S i).a (S i).b (S i).c (S i).d F G

theorem sum_quartet_read{ι:Type*}[Fintype ι](S:ι→FourSlots N)(F G:P N):
 sumQuartets S F G=∫z:Fin 3×Edge N→ℂ,
  (∑i:ι,slotKernel (triCenter z 0) (triCenter z 1) (S i))*triLongL z F*triLongR z G
  ∂Gaussian.ensemble (Fin 3×Edge N):=by
 unfold sumQuartets
 have H(i:ι):quartetPair (S i).a (S i).b (S i).c (S i).d F G=
  ∫z,quartetValue z F G (S i) ∂Gaussian.ensemble (Fin 3×Edge N):=rfl
 have L(i:ι):Integrable (fun z:Fin 3×Edge N→ℂ=>quartetValue z F G (S i)) (Gaussian.ensemble (Fin 3×Edge N)):=
  Gaussian.integrable_pair (quarticL (S i).a (S i).b F) (quarticR (S i).c (S i).d G)
 simp_rw [H]
 rw [←integral_finsetSum _ (fun i _=>L i)]
 apply integral_congr_ae
 filter_upwards [] with z
 simp_rw [quartet_value_read,←sum_mul]

theorem sum_quartet_integrable{ι:Type*}[Fintype ι](S:ι→FourSlots N)(F G:P N):
 Integrable (fun z:Fin 3×Edge N→ℂ=>(∑i:ι,slotKernel (triCenter z 0) (triCenter z 1) (S i))*triLongL z F*triLongR z G)
  (Gaussian.ensemble (Fin 3×Edge N)):=by
 have L(i:ι):Integrable (fun z:Fin 3×Edge N→ℂ=>quartetValue z F G (S i)) (Gaussian.ensemble (Fin 3×Edge N)):=
  Gaussian.integrable_pair (quarticL (S i).a (S i).b F) (quarticR (S i).c (S i).d G)
 have H:Integrable (fun z:Fin 3×Edge N→ℂ=>∑i:ι,quartetValue z F G (S i)) (Gaussian.ensemble (Fin 3×Edge N)):=
  integrable_finsetSum _ (fun i _=>L i)
 convert H using 1
 funext z
 simp_rw [quartet_value_read,←sum_mul]

def lapSlots(i:Edge N×Edge N):FourSlots N:=⟨i.1,swapEdge i.1,i.2,swapEdge i.2⟩
def hessianSlots(i:Edge N×Edge N):FourSlots N:=⟨i.1,i.2,i.1,i.2⟩
def contiguousSlots(i:Edge N×Edge N):FourSlots N:=
 ⟨(i.1.2,i.1.1),(i.2.1,i.1.2),i.2,(i.2.2,i.1.1)⟩
def alternatingSlots(i:Edge N×Edge N):FourSlots N:=
 ⟨(i.1.2,i.1.1),(i.2.2,i.2.1),(i.1.2,i.2.1),(i.2.2,i.1.1)⟩

lemma trace_two_sum(A B:Mat N):Matrix.trace (A*B)=∑e:Edge N,A e.1 e.2*B e.2 e.1:=by
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type]
lemma trace_four_sum(A B C D:Mat N):Matrix.trace (A*B*C*D)=
 ∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,A a b*B b c*C c d*D d a:=by
 rw [Matrix.mul_assoc,Matrix.mul_assoc]
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mul_sum]
 apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb
 apply sum_congr rfl;intro c hc;apply sum_congr rfl;intro d hd;ring

lemma sum_lap_kernel(A B:Mat N):
 (∑i:Edge N×Edge N,slotKernel A B (lapSlots i))=Matrix.trace (Aᴴ*Aᴴ)*Matrix.trace (B*B):=by
 rw [Fintype.sum_prod_type,trace_two_sum,trace_two_sum,sum_mul]
 apply sum_congr rfl;intro e he
 rw [mul_sum]
 apply sum_congr rfl;intro g hg
 simp only [slotKernel,lapSlots,swapEdge,Matrix.conjTranspose_apply]
 change (conj (A e.1 e.2)*conj (A e.2 e.1))*(B g.1 g.2*B g.2 g.1)=conj (A e.2 e.1)*conj (A e.1 e.2)*(B g.1 g.2*B g.2 g.1)
 ring

lemma sum_hessian_kernel(A B:Mat N):
 (∑i:Edge N×Edge N,slotKernel A B (hessianSlots i))=(Matrix.trace (Aᴴ*B))^2:=by
 rw [Fintype.sum_prod_type,trace_dagger_sum,pow_two,sum_mul]
 apply sum_congr rfl;intro e he
 rw [mul_sum]
 apply sum_congr rfl;intro f hf
 simp only [slotKernel,hessianSlots]
 ring

lemma sum_contiguous_kernel(A B:Mat N):
 (∑i:Edge N×Edge N,slotKernel A B (contiguousSlots i))=Matrix.trace (Aᴴ*Aᴴ*B*B):=by
 rw [Fintype.sum_prod_type,trace_four_sum]
 simp_rw [Fintype.sum_prod_type]
 apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb
 apply sum_congr rfl;intro c hc;apply sum_congr rfl;intro d hd
 simp only [slotKernel,contiguousSlots,Matrix.conjTranspose_apply]
 change conj (A b a)*conj (A c b)*(B c d*B d a)=conj (A b a)*conj (A c b)*B c d*B d a
 ring

lemma sum_alternating_kernel(A B:Mat N):
 (∑i:Edge N×Edge N,slotKernel A B (alternatingSlots i))=Matrix.trace (Aᴴ*B*Aᴴ*B):=by
 rw [Fintype.sum_prod_type,trace_four_sum]
 simp_rw [Fintype.sum_prod_type]
 apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb
 apply sum_congr rfl;intro c hc;apply sum_congr rfl;intro d hd
 simp only [slotKernel,alternatingSlots,Matrix.conjTranspose_apply]
 change conj (A b a)*conj (A d c)*(B b c*B d a)=conj (A b a)*B b c*conj (A d c)*B d a
 ring

#print axioms sum_quartet_read
#print axioms sum_lap_kernel
#print axioms sum_hessian_kernel
#print axioms sum_contiguous_kernel
#print axioms sum_alternating_kernel
end AdS5CFT4.Protected.OneBridge
