import AdS5CFT4.Moduli.LocalizedStabilizer
/-! Conditional 20′ order-parameter direction for an SO(5)-preserving
localized S⁵ point. Classify actual six-by-six traceless real tensor
invariants of the stabilizer. The coefficient is not derived:
neither its nonzero value in a CFT thermal state nor a numerical
localized-black-hole vev is claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Matrix Equiv
open scoped BigOperators Matrix

def invariantSO5(Q:Mat6):Prop:=∀R:Mat5,rotation R→block R*Q*(block R)ᵀ=Q
def pairSign(i j k:Fin 5):ℝ:=if k=i∨k=j then -1 else 1
def oneSign(i k:Fin 5):ℝ:=if k=i then -1 else 1
def liftSign(d:Fin 5→ℝ):Six→ℝ | Sum.inl _=>1 | Sum.inr i=>d i

theorem pair_rotation {i j:Fin 5}(h:i≠j):rotation (diagonal (pairSign i j)):=by
  constructor
  · rw [diagonal_transpose,diagonal_mul_diagonal']
    ext a b
    by_cases h:a=b
    · subst b;simp [pairSign,Matrix.one_apply];split_ifs<;>norm_num
    · simp [h,Matrix.one_apply]
  · rw [det_diagonal]
    fin_cases i<;>fin_cases j<;>norm_num [pairSign,Fin.prod_univ_succ] at *
theorem oneSign_det(i:Fin 5):(diagonal (oneSign i)).det= -1:=by
  rw [det_diagonal]
  fin_cases i<;>norm_num [oneSign,Fin.prod_univ_succ]
theorem oneSign_orth(i:Fin 5):(diagonal (oneSign i))ᵀ*diagonal (oneSign i)=1:=by
  rw [diagonal_transpose,diagonal_mul_diagonal']
  ext a b
  by_cases h:a=b
  · subst b;simp [oneSign,Matrix.one_apply];split_ifs<;>norm_num
  · simp [h,Matrix.one_apply]

theorem block_sign(d:Fin 5→ℝ):block (diagonal d)=diagonal (liftSign d):=by
  ext i j
  rcases i with i|i<;>rcases j with j|j<;>simp [block,liftSign,Matrix.one_apply,Matrix.diagonal_apply]
theorem diag_conj {I:Type*}[Fintype I][DecidableEq I](d:I→ℝ)(Q:Matrix I I ℝ)(i j:I):
    (diagonal d*Q*(diagonal d)ᵀ) i j=d i*Q i j*d j:=by
  rw [diagonal_transpose,mul_diagonal,diagonal_mul]
theorem third_index(i j:Fin 5):∃k:Fin 5,k≠i∧k≠j:=by
  fin_cases i<;>fin_cases j<;>first
    | exact ⟨0,by decide,by decide⟩
    | exact ⟨1,by decide,by decide⟩
    | exact ⟨2,by decide,by decide⟩

theorem north_mixed_zero {Q:Mat6}(inv:invariantSO5 Q)(i:Fin 5):
    Q (Sum.inl 0) (Sum.inr i)=0∧Q (Sum.inr i) (Sum.inl 0)=0:=by
  obtain ⟨j,hj,_⟩:=third_index i i
  have e:=inv (diagonal (pairSign i j)) (pair_rotation (Ne.symm hj))
  rw [block_sign] at e
  have a:=congrArg (fun M:Mat6=>M (Sum.inl 0) (Sum.inr i)) e
  have b:=congrArg (fun M:Mat6=>M (Sum.inr i) (Sum.inl 0)) e
  change (diagonal (liftSign (pairSign i j))*Q*(diagonal (liftSign (pairSign i j)))ᵀ) (Sum.inl 0) (Sum.inr i)=_ at a
  change (diagonal (liftSign (pairSign i j))*Q*(diagonal (liftSign (pairSign i j)))ᵀ) (Sum.inr i) (Sum.inl 0)=_ at b
  rw [diag_conj] at a b
  simp [liftSign,pairSign] at a b
  exact ⟨by linarith,by linarith⟩
theorem transverse_offdiag_zero {Q:Mat6}(inv:invariantSO5 Q){i j:Fin 5}(h:i≠j):
    Q (Sum.inr i) (Sum.inr j)=0:=by
  obtain ⟨k,ki,kj⟩:=third_index i j
  have e:=inv (diagonal (pairSign i k)) (pair_rotation (Ne.symm ki))
  rw [block_sign] at e
  have a:=congrArg (fun M:Mat6=>M (Sum.inr i) (Sum.inr j)) e
  change (diagonal (liftSign (pairSign i k))*Q*(diagonal (liftSign (pairSign i k)))ᵀ) (Sum.inr i) (Sum.inr j)=_ at a
  rw [diag_conj] at a
  simp [liftSign,pairSign,Ne.symm h,Ne.symm kj] at a
  linarith

def signedSwap(i j:Fin 5):Mat5:=diagonal (oneSign i)*(Equiv.swap i j).permMatrix ℝ
theorem signedSwap_rotation {i j:Fin 5}(h:i≠j):rotation (signedSwap i j):=by
  constructor
  · unfold signedSwap
    rw [transpose_mul,←Matrix.mul_assoc,Matrix.mul_assoc ((Equiv.swap i j).permMatrix ℝ)ᵀ,
      oneSign_orth,Matrix.mul_one,transpose_permMatrix,←permMatrix_mul]
    simp
  · unfold signedSwap
    rw [det_mul,oneSign_det,det_permutation,Equiv.Perm.sign_swap h]
    norm_num

theorem lower_conj(R:Mat5)(Q:Mat6):lower (block R*Q*(block R)ᵀ)=R*lower Q*Rᵀ:=by
  change (block R*Q*(block R)ᵀ).toBlocks₂₂=R*Q.toBlocks₂₂*Rᵀ
  conv_lhs=>rw [←Matrix.fromBlocks_toBlocks Q]
  simp [block,Matrix.fromBlocks_multiply,Matrix.fromBlocks_transpose]

theorem perm_conj_entry(σ:Equiv.Perm (Fin 5))(Q:Mat5)(i j:Fin 5):
    (σ.permMatrix ℝ*Q*(σ.permMatrix ℝ)ᵀ) i j=Q (σ i) (σ j):=by
  rw [transpose_permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  simp [Matrix.submatrix_apply,Equiv.Perm.inv_def]
theorem signedSwap_diagonal(i j:Fin 5)(Q:Mat5):
    (signedSwap i j*Q*(signedSwap i j)ᵀ) i i=Q j j:=by
  have eq:signedSwap i j*Q*(signedSwap i j)ᵀ=
      diagonal (oneSign i)*((Equiv.swap i j).permMatrix ℝ*Q*((Equiv.swap i j).permMatrix ℝ)ᵀ)*(diagonal (oneSign i))ᵀ:=by
    simp only [signedSwap,transpose_mul,Matrix.mul_assoc]
  rw [eq,diag_conj,perm_conj_entry]
  simp [oneSign,Equiv.swap_apply_left]
theorem transverse_diagonal_equal {Q:Mat6}(inv:invariantSO5 Q)(i j:Fin 5):
    Q (Sum.inr i) (Sum.inr i)=Q (Sum.inr j) (Sum.inr j):=by
  by_cases h:i=j
  · subst j;rfl
  · have eq:=congrArg lower (inv (signedSwap i j) (signedSwap_rotation h))
    rw [lower_conj] at eq
    have a:=congrArg (fun R:Mat5=>R i i) eq
    change (signedSwap i j*lower Q*(signedSwap i j)ᵀ) i i=lower Q i i at a
    rw [signedSwap_diagonal] at a
    exact a.symm

def orderTensor(A:ℝ):Mat6:=fun i j=>A*(north i*north j-(if i=j then 1/6 else 0))
theorem invariant_traceless_shape {Q:Mat6}(inv:invariantSO5 Q)(tr:Matrix.trace Q=0):
    ∃!A:ℝ,Q=orderTensor A:=by
  let q:=Q (Sum.inr 0) (Sum.inr 0)
  have d(i:Fin 5):Q (Sum.inr i) (Sum.inr i)=q:=transverse_diagonal_equal inv i 0
  have tr0:Q (Sum.inl 0) (Sum.inl 0)+5*q=0:=by
    unfold Matrix.trace at tr
    simpa [Fintype.sum_sum_type,Fin.sum_univ_one,d,Finset.sum_const] using tr
  refine ⟨-6*q,?_,?_⟩
  · ext i j
    rcases i with i|i<;>rcases j with j|j
    · fin_cases i;fin_cases j
      simp [orderTensor,north];linarith
    · fin_cases i
      simp [orderTensor,north,(north_mixed_zero inv j).1]
    · fin_cases j
      simp [orderTensor,north,(north_mixed_zero inv i).2]
    · by_cases h:i=j
      · subst j;simp [orderTensor,north,d];ring
      · simp [orderTensor,north,h,transverse_offdiag_zero inv h]
  · intro A e
    have h:=congrArg (fun M:Mat6=>M (Sum.inr 0) (Sum.inr 0)) e
    change q=orderTensor A (Sum.inr 0) (Sum.inr 0) at h
    simp [orderTensor,north] at h
    linarith
theorem orderTensor_block(A:ℝ):orderTensor A=
    Matrix.fromBlocks ((5*A/6)•(1:Matrix (Fin 1) (Fin 1) ℝ)) 0 0 ((-A/6)•(1:Mat5)):=by
  ext i j
  rcases i with i|i<;>rcases j with j|j
  · fin_cases i;fin_cases j;simp [orderTensor,north,Matrix.one_apply];ring
  · simp [orderTensor,north]
  · simp [orderTensor,north]
  · by_cases h:i=j<;>simp [orderTensor,north,Matrix.one_apply,h]<;>ring
theorem orderTensor_traceless(A:ℝ):Matrix.trace (orderTensor A)=0:=by
  unfold Matrix.trace
  simp [Fintype.sum_sum_type,Fin.sum_univ_one,orderTensor,north,Finset.sum_const]
  ring
theorem orderTensor_invariant(A:ℝ):invariantSO5 (orderTensor A):=by
  intro R h
  have rr:R*Rᵀ=1:=mul_eq_one_comm.mp h.1
  rw [orderTensor_block]
  unfold block
  simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_transpose,smul_mul_assoc,mul_smul_comm,rr]
theorem exactly_one_invariant_direction(Q:Mat6):
    (invariantSO5 Q∧Matrix.trace Q=0)↔∃!A:ℝ,Q=orderTensor A:=by
  constructor
  · rintro ⟨h,t⟩;exact invariant_traceless_shape h t
  · rintro ⟨A,h,_⟩
    rw [h]
    exact ⟨orderTensor_invariant A,orderTensor_traceless A⟩
#print axioms exactly_one_invariant_direction
#print axioms invariant_traceless_shape
end AdS5CFT4.Moduli.Localized
