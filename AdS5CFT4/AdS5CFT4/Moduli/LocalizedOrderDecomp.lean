import AdS5CFT4.Moduli.LocalizedOrderParameter
/-! Actual linear splitting under the north-point SO(5) stabilizer:
the six-vector is an invariant singlet plus a genuine rotating
five-vector. A symmetric traceless six-tensor similarly decomposes
into a singlet, mixed five-vector, and traceless symmetric transverse
five-by-five tensor (dimensions 1+5+14). No thermal masses or
order-parameter amplitudes are asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Matrix
open scoped BigOperators Matrix

abbrev Vec6:=Six→ℝ
abbrev Vec5:=Fin 5→ℝ
def vectorParts(v:Vec6):ℝ×Vec5:=(v (Sum.inl 0),fun i=>v (Sum.inr i))
def assembleVector(p:ℝ×Vec5):Vec6 | Sum.inl _=>p.1 | Sum.inr i=>p.2 i
theorem vectorParts_inverse(v:Vec6):assembleVector (vectorParts v)=v:=by
  funext i
  rcases i with i|i
  · fin_cases i;rfl
  · rfl
theorem assembleVector_inverse(p:ℝ×Vec5):vectorParts (assembleVector p)=p:=by
  rcases p with ⟨s,v⟩;rfl
theorem block_vector_action(R:Mat5)(v:Vec6):
    vectorParts (block R *ᵥ v)=((vectorParts v).1,R *ᵥ (vectorParts v).2):=by
  apply Prod.ext
  · simp [vectorParts,block,Matrix.mulVec, dotProduct,Fintype.sum_sum_type,Fin.sum_univ_one]
  · funext i
    simp [vectorParts,block,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

def STF {I:Type*}[Fintype I](Q:Matrix I I ℝ):Prop:=Qᵀ=Q∧Matrix.trace Q=0
def singlet(Q:Mat6):ℝ:=Q (Sum.inl 0) (Sum.inl 0)
def mixed(Q:Mat6):Vec5:=fun i=>Q (Sum.inr i) (Sum.inl 0)
def transverseSTF(Q:Mat6):Mat5:=lower Q+(singlet Q/5)•1
def assembleTensor(s:ℝ)(v:Vec5)(B:Mat5):Mat6:=
  Matrix.fromBlocks (s•(1:Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ j=>v j) (fun i _=>v i) (B-(s/5)•1)

theorem trace_parts(Q:Mat6):Matrix.trace Q=singlet Q+Matrix.trace (lower Q):=by
  unfold Matrix.trace singlet lower
  rw [Fintype.sum_sum_type]
  simp [Matrix.diag]

theorem transverse_STF {Q:Mat6}(h:STF Q):STF (transverseSTF Q):=by
  constructor
  · have e:(lower Q)ᵀ=lower Q:=by
      ext i j
      exact congrArg (fun M:Mat6=>M (Sum.inr i) (Sum.inr j)) h.1
    unfold transverseSTF;rw [transpose_add,e,transpose_smul,transpose_one]
  · unfold transverseSTF
    rw [trace_add,trace_smul,trace_one]
    norm_num
    have e:=trace_parts Q
    rw [h.2] at e
    linarith
theorem exact_tensor_reconstruction {Q:Mat6}(h:STF Q):
    assembleTensor (singlet Q) (mixed Q) (transverseSTF Q)=Q:=by
  ext i j
  rcases i with i|i<;>rcases j with j|j
  · fin_cases i;fin_cases j
    change ((singlet Q)•(1:Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = Q (Sum.inl 0) (Sum.inl 0)
    simp [singlet]
  · fin_cases i
    have e:=congrArg (fun M:Mat6=>M (Sum.inl 0) (Sum.inr j)) h.1
    change Q (Sum.inr j) (Sum.inl 0)=Q (Sum.inl 0) (Sum.inr j)
    exact e
  · fin_cases j;rfl
  · change (lower Q+(singlet Q/5)•1-(singlet Q/5)•1) i j=Q (Sum.inr i) (Sum.inr j)
    rw [add_sub_cancel_right]
    rfl

theorem assembled_parts(s:ℝ)(v:Vec5)(B:Mat5):
    singlet (assembleTensor s v B)=s∧mixed (assembleTensor s v B)=v∧
    transverseSTF (assembleTensor s v B)=B:=by
  constructor
  · change (s•(1:Matrix (Fin 1) (Fin 1) ℝ)) 0 0=s
    simp
  constructor
  · rfl
  · unfold transverseSTF
    rw [show singlet (assembleTensor s v B)=s by
      change (s•(1:Matrix (Fin 1) (Fin 1) ℝ)) 0 0=s
      simp]
    have e:lower (assembleTensor s v B)=B-(s/5)•1:=rfl
    rw [e,sub_add_cancel]

theorem block_tensor_parts(R:Mat5)(Q:Mat6):
    block R*Q*(block R)ᵀ=
      Matrix.fromBlocks Q.toBlocks₁₁ (Q.toBlocks₁₂*Rᵀ) (R*Q.toBlocks₂₁) (R*Q.toBlocks₂₂*Rᵀ):=by
  conv_lhs=>rw [←Matrix.fromBlocks_toBlocks Q]
  simp [block,Matrix.fromBlocks_multiply,Matrix.fromBlocks_transpose]
theorem actual_tensor_action {R:Mat5}(rr:rotation R)(Q:Mat6):
    singlet (block R*Q*(block R)ᵀ)=singlet Q∧
    mixed (block R*Q*(block R)ᵀ)=R *ᵥ mixed Q∧
    transverseSTF (block R*Q*(block R)ᵀ)=R*transverseSTF Q*Rᵀ:=by
  have e:singlet (block R*Q*(block R)ᵀ)=singlet Q:=by
    rw [block_tensor_parts];rfl
  refine ⟨e,?_,?_⟩
  · funext i
    rw [block_tensor_parts]
    simp [mixed,Matrix.fromBlocks_apply₂₁,Matrix.mul_apply,Matrix.toBlocks₂₁,mulVec,dotProduct]
  · unfold transverseSTF
    rw [e,lower_conj,Matrix.mul_add,Matrix.add_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc]
    have h:R*Rᵀ=1:=mul_eq_one_comm.mp rr.1
    rw [h]
#print axioms block_vector_action
#print axioms transverse_STF
#print axioms exact_tensor_reconstruction
#print axioms actual_tensor_action
end AdS5CFT4.Moduli.Localized
