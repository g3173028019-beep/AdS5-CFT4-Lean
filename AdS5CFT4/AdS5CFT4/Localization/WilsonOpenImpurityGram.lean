import AdS5CFT4.Localization.WilsonOpenColor
/-! Finite-color one-impurity open words on a fundamental Wilson line.
Independent complex Z and X matrices are the two true tree covariances
in the U(N) model. The planar basis of impurity positions is not
assumed orthogonal. The additional fixed edge closes the trace of
the open word against its conjugate, not a propagating field. -/
noncomputable section
open Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.WilsonOpenPath
open AdS5CFT4.Protected Gaussian WilsonOpenWick WilsonOpenColor
open AdS4CFT3.M2AllRankTraceGram (edgeWord)

abbrev MarkState(N:ℕ):=Bool×(Fin N×Fin N)→ℂ
def markEdge{N m:ℕ}(r:Fin (m+1))(U:Path N m)(i:Fin (m+1)):
    Bool×(Fin N×Fin N):=(decide (i=r),openEdge U i)
def markWord{N m:ℕ}(r:Fin (m+1))(U:Path N m)(z:MarkState N):ℂ:=
    ∏i,z (markEdge r U i)
def markPair{N m:ℕ}(r s:Fin (m+1))(U V:Path N m)(z:MarkState N):ℂ:=
    conj (markWord s V z)*markWord r U z
def markMatrices{N m:ℕ}(r:Fin (m+1))(z:MarkState N)(i:Fin (m+1)):Mat N:=
    fun a b=>z (decide (i=r),(a,b))
def markGram{N m:ℕ}(r s:Fin (m+1))(z:MarkState N):ℂ:=
    Matrix.trace (productMatrices (markMatrices r z)*(productMatrices (markMatrices s z))ᴴ)

theorem mark_entry{N m:ℕ}(r:Fin (m+1))(z:MarkState N)(a b:Fin N):
    productMatrices (markMatrices r z) a b=∑u:Fin m→Fin N,markWord r (pathColor a b u) z:=by
  rw [actual_open_path]
  apply sum_congr rfl
  intro u _
  unfold pathTerm markWord markEdge openEdge pathColor markMatrices
  apply prod_congr rfl
  intro i _
  rw [Fin.snoc_castSucc,snoc_cons_succ]

theorem mark_trace{N m:ℕ}(r s:Fin (m+1))(z:MarkState N):
    markGram r s z=∑a:Fin N,∑b:Fin N,∑u:Fin m→Fin N,∑v:Fin m→Fin N,
      markPair r s (pathColor a b u) (pathColor a b v) z:=by
  change (∑a:Fin N,∑b:Fin N,productMatrices (markMatrices r z) a b*
      conj (productMatrices (markMatrices s z) a b))=_
  simp_rw [mark_entry,map_sum,sum_mul,mul_sum]
  apply sum_congr rfl;intro a _
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro u _
  apply sum_congr rfl;intro v _
  unfold markPair
  ring

theorem mark_readout{N m:ℕ}(r s:Fin (m+1))(z:MarkState N):
    (∑U:Path N m,∑V:Path N m,if endpoints U V then markPair r s U V z else 0)=markGram r s z:=by
  rw [←Equiv.sum_comp (fullPathEquiv N m)]
  simp_rw [←Equiv.sum_comp (fullPathEquiv N m),Fintype.sum_prod_type]
  simp only [fullPathEquiv,Equiv.coe_fn_mk,endpoints,path_start,path_end]
  rw [mark_trace]
  apply sum_congr rfl;intro a _
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro u _
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · simp
    · intro b' _ NE;simp [NE.symm]
    · simp
  · intro a' _ NE;simp [NE.symm]
  · simp

theorem mark_sewing{N m:ℕ}(r s:Fin (m+1))(U V:Path N m)(p:Equiv.Perm (Fin (m+1))):
    markEdge r U ∘ p=markEdge s V ↔ p s=r ∧ openEdge U ∘ p=openEdge V:=by
  constructor
  · intro H
    have B:=congrArg Prod.fst (congrFun H s)
    change decide (p s=r)=decide (s=s) at B
    simp at B
    exact ⟨B,funext (fun i=>congrArg Prod.snd (congrFun H i))⟩
  · rintro ⟨P,E⟩
    funext i
    apply Prod.ext
    · change decide (p i=r)=decide (i=s)
      rw [←P]
      simp
    · exact congrFun E i

lemma mark_pair_L1{N m:ℕ}(r s:Fin (m+1))(U V:Path N m):
    Integrable (markPair r s U V) (ensemble (Bool×(Fin N×Fin N))):=actual_L1 _ _

theorem mark_measured{N m:ℕ}(r s:Fin (m+1)):
    ∫z,markGram r s z ∂ensemble (Bool×(Fin N×Fin N))=
      ∑U:Path N m,∑V:Path N m,if endpoints U V then (sew (markEdge r U) (markEdge s V):ℂ) else 0:=by
  simp_rw [←mark_readout]
  have I(U V:Path N m):Integrable (fun z=>if endpoints U V then markPair r s U V z else 0)
      (ensemble (Bool×(Fin N×Fin N))):=by
    by_cases E:endpoints U V <;>simp [E,mark_pair_L1]
  rw [integral_finsetSum _ (fun U _=>integrable_finsetSum _ (fun V _=>I U V))]
  simp_rw [integral_finsetSum _ (fun V _=>I _ V)]
  apply sum_congr rfl;intro U _
  apply sum_congr rfl;intro V _
  by_cases H:endpoints U V
  · simp only [if_pos H]
    unfold markPair markWord;exact actual_sewing _ _
  · simp [H]

theorem actual_marked_color{N m:ℕ}(r s:Fin (m+1)):
    ∫z,markGram r s z ∂ensemble (Bool×(Fin N×Fin N))=
    ∑p:Equiv.Perm (Fin (m+1)),if p s=r then
      (N:ℂ)^(cycles (loopPerm (finRotate (m+2)) (finRotate (m+2)) (extendPerm p))) else 0:=by
  rw [mark_measured]
  have A(U V:Path N m):(if endpoints U V then (sew (markEdge r U) (markEdge s V):ℂ) else 0)=
    ∑p:Equiv.Perm (Fin (m+1)),if p s=r then
      (if edgeWord (finRotate (m+2)) U ∘ extendPerm p=edgeWord (finRotate (m+2)) V then (1:ℂ) else 0) else 0:=by
    simp_rw [closing_equiv]
    by_cases H:endpoints U V
    · simp only [H,ite_true,true_and,sew,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mark_sewing]
      apply sum_congr rfl;intro p _
      by_cases E:p s=r <;> simp [E]
    · simp [H]
  simp_rw [A]
  conv_lhs=>enter [2,U];rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl;intro p _
  by_cases E:p s=r
  · simp only [if_pos E]
    rw [sum_comm]
    exact_mod_cast single_match_sum N (finRotate (m+2)) (finRotate (m+2)) (extendPerm p)
  · simp [E]

#print axioms mark_trace
#print axioms mark_measured
#print axioms actual_marked_color
end AdS5CFT4.Localization.WilsonOpenPath
