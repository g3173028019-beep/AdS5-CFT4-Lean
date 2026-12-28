import AdS5CFT4.Protected.Mixed22ppDoubleCrossMeasure

/-! Literal five-matrix Gaussian reading of the double-cross Wick
sector: two mixed quadratic insertions are actual matrix traces
of A₀†B₀ and C₀†D₀, including the correct conjugate transpose.
Every spectator integral in the finite expansion is a genuine
integrable polynomial Gram entry. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset MeasureTheory Matrix
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma eval_slotTag{κ:Type*}[Fintype κ](a:κ)(F:P N)(z:κ×Edge N→ℂ):
 eval z (slotTag a F)=eval (fun e=>z (a,e)) F:=by unfold slotTag;rw [eval_rename];rfl
lemma eval_multiSpread{κ:Type*}[Fintype κ](S:Finset κ)(F:P N)(z:κ×Edge N→ℂ):
 eval z (multiSpread S F)=eval (fun e=>∑a∈S,z (a,e)) F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp [multiSpread]
 | add p q hp hq=>simp [map_add,hp,hq]
 | mul_X p j hp=>simp [map_mul,hp,multiSpread_X,map_sum]

def centerAt(z:Fin 5×Edge N→ℂ)(a:Fin 5):Mat N:=tracelessPart (fun i j=>z (a,(i,j)))
lemma eval_centerXi(a:Fin 5)(e:Edge N)(z:Fin 5×Edge N→ℂ):
 eval z (slotTag a (centerXi e))=centerAt z a e.1 e.2:=by
 rw [eval_slotTag]
 rcases e with ⟨i,j⟩
 exact congrArg (fun A:Mat N=>A i j) (eval_tMat (fun e=>z (a,e)))

lemma trace_dagger_sum(A B:Mat N):
 Matrix.trace (Aᴴ*B)=∑e:Edge N,conj (A e.1 e.2)*B e.1 e.2:=by
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
 exact sum_comm

def crossLeft(e f:Edge N)(F:P N):P5 N:=
 (slotTag (0:Fin 5) (centerXi e)*slotTag (2:Fin 5) (centerXi f))*multiSpread sb F
def crossRight(e f:Edge N)(F:P N):P5 N:=
 (slotTag (1:Fin 5) (centerXi e)*slotTag (3:Fin 5) (centerXi f))*multiSpread sa F
def crossValue(z:Fin 5×Edge N→ℂ)(F:P N)(e f:Edge N):ℂ:=
 conj (eval z (crossLeft e f F))*eval z (crossRight e f F)

lemma cross_value(z:Fin 5×Edge N→ℂ)(F:P N)(e f:Edge N):
 crossValue z F e f=
  conj (centerAt z 0 e.1 e.2*centerAt z 2 f.1 f.2*eval (fun e=>∑a∈sb,z (a,e)) F)*
  (centerAt z 1 e.1 e.2*centerAt z 3 f.1 f.2*eval (fun e=>∑a∈sa,z (a,e)) F):=by
 unfold crossValue crossLeft crossRight
 simp only [map_mul,eval_centerXi,eval_multiSpread]

lemma cross_sum_value(z:Fin 5×Edge N→ℂ)(F:P N):
 4*(∑e:Edge N,∑f:Edge N,crossValue z F e f)=
  4*Matrix.trace ((centerAt z 0)ᴴ*centerAt z 1)*Matrix.trace ((centerAt z 2)ᴴ*centerAt z 3)*
  conj (eval (fun e=>∑a∈sb,z (a,e)) F)*eval (fun e=>∑a∈sa,z (a,e)) F:=by
 rw [trace_dagger_sum,trace_dagger_sum]
 let A(e:Edge N):ℂ:=centerAt z 0 e.1 e.2
 let B(e:Edge N):ℂ:=centerAt z 1 e.1 e.2
 let Cc(e:Edge N):ℂ:=centerAt z 2 e.1 e.2
 let D(e:Edge N):ℂ:=centerAt z 3 e.1 e.2
 let L:ℂ:=eval (fun e=>∑a∈sb,z (a,e)) F
 let R:ℂ:=eval (fun e=>∑a∈sa,z (a,e)) F
 have E(e:Edge N):(∑f:Edge N,crossValue z F e f)=
   (conj (A e)*B e)*(∑f:Edge N,conj (Cc f)*D f)*(conj L*R):=by
  rw [mul_sum,sum_mul]
  apply sum_congr rfl;intro f hf
  rw [cross_value]
  change conj (A e*Cc f*L)*(B e*D f*R)=_
  simp only [map_mul];ring
 simp_rw [E]
 change 4*(∑e:Edge N,(conj (A e)*B e)*(∑f:Edge N,conj (Cc f)*D f)*(conj L*R))=
  4*(∑e:Edge N,conj (A e)*B e)*(∑f:Edge N,conj (Cc f)*D f)*conj L*R
 rw [←sum_mul,←sum_mul]
 ring

lemma cross_integrable(F:P N)(e f:Edge N):
 Integrable (fun z:Fin 5×Edge N→ℂ=>crossValue z F e f) (Gaussian.ensemble (Fin 5×Edge N)):=
 Gaussian.integrable_pair (crossLeft e f F) (crossRight e f F)

theorem literal_double_cross(F:P N):
 doubleCross22p F=∫z:Fin 5×Edge N→ℂ,
  4*Matrix.trace ((centerAt z 0)ᴴ*centerAt z 1)*Matrix.trace ((centerAt z 2)ᴴ*centerAt z 3)*
  conj (eval (fun e=>∑a∈sb,z (a,e)) F)*eval (fun e=>∑a∈sa,z (a,e)) F
  ∂Gaussian.ensemble (Fin 5×Edge N):=by
 have H(e f:Edge N):doubleCrossPair e f F=∫z,crossValue z F e f ∂Gaussian.ensemble (Fin 5×Edge N):=rfl
 unfold doubleCross22p
 simp_rw [H,←integral_finsetSum _ (fun f _=>cross_integrable F _ f)]
 rw [←integral_finsetSum _ (fun e _=>integrable_finsetSum _ (fun f _=>cross_integrable F e f)),←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with z
 exact cross_sum_value z F

#print axioms literal_double_cross
end AdS5CFT4.Protected.OneBridge
