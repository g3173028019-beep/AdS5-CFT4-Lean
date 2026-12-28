import AdS5CFT4.Protected.QuarticLoopAdjointProjector
/-! The actual quartic two-slot operators act diagonally on the
embedded adjoint. Its raw and monic SPO eigenvalues differ at
finite rank; no diagonalization of the remaining pair space. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
open scoped Classical
variable {N:ℕ}

def rawPairQ(N:ℕ):Matrix (PI N) (PI N) ℂ:=Matrix.of fun i j=>
 quarticValue (T (swap i.1)) (T (swap i.2)) (T j.1) (T j.2)
def spoPairQ(N:ℕ):Matrix (PI N) (PI N) ℂ:=Matrix.of fun i j=>
 spoValue (T (swap i.1)) (T (swap i.2)) (T j.1) (T j.2)
def rawBridge(N:ℕ):ℂ:=((N:ℂ)^2-6)/(3*N)

def compressedRaw(B C:M N):E N:=traceless N*quarticJ B C*traceless N

lemma compressed_raw_entry(B C:M N)(i j:I N):
 compressedRaw B C i j=quarticValue B C (T j) (T (swap i)):=by
 let X:=unflat (quarticJ B C*ᵥflat (T j))
 have H:compressedRaw B C*ᵥflat (unit j)=flat (centeredMatrix X):=by
  rw [compressedRaw,←mulVec_mulVec,←mulVec_mulVec,traceless_vec]
  change traceless N*ᵥ(quarticJ B C*ᵥflat (T j))=_
  rw [←show flat X=quarticJ B C*ᵥflat (T j) from flat_unflat _,traceless_vec]
 have E:=congrFun H i
 rw [flat_unit,mulVec_single_one] at E
 change compressedRaw B C i j=centeredMatrix X i.1 i.2 at E
 rw [E,←trace_dual_center,trace_mul_comm,←trace_dot]
 change flat (T (swap i))ᵀ⬝ᵥflat X=_
 rw [show flat X=quarticJ B C*ᵥflat (T j) from flat_unflat _,quartic_action]

lemma compressed_trace_raw(hN:N≠0)(A B C:M N):
 trace (projected A*compressedRaw B C)=trace (projected A*quarticJ B C):=by
 let P:=traceless N
 have hp:P*P=P:=trace_projector_idem hN
 unfold projected compressedRaw
 change trace ((P*Jordan A*P)*(P*quarticJ B C*P))=_
 have E:(P*Jordan A*P)*(P*quarticJ B C*P)=(P*Jordan A)*(P*P)*quarticJ B C*P:=by noncomm_ring
 rw [E,hp,trace_mul_comm _ P]
 have H:P*(P*Jordan A*P*quarticJ B C)=(P*P)*Jordan A*P*quarticJ B C:=by noncomm_ring
 rw [H,hp]

lemma raw_bridge_actual(hN:N≠0)(a i j:I N):
 (∑u:I N,∑v:I N,D a v (swap u)*quarticValue (T i) (T j) (T u) (T (swap v)))=rawBridge N*D a i j:=by
 have H:(∑u:I N,∑v:I N,D a v (swap u)*quarticValue (T i) (T j) (T u) (T (swap v)))=
  trace (projected (T a)*compressedRaw (T i) (T j)):=by
  simp only [trace,diag_apply,Matrix.mul_apply,projected_entry,compressed_raw_entry,D]
 rw [H,compressed_trace_raw hN,projected_quartic hN _ _ _ (T_trace hN _) (T_trace hN _) (T_trace hN _),rawBridge,D]

lemma raw_Q_embed(hN:N≠0):rawPairQ N*embedD N=rawBridge N•embedD N:=by
 ext i a
 rcases i with ⟨k,l⟩
 simp only [Matrix.mul_apply,rawPairQ,embedD,Matrix.of_apply]
 rw [Fintype.sum_prod_type]
 change _= _ * D a (swap k) (swap l)
 rw [←raw_bridge_actual hN a (swap k) (swap l)]
 apply sum_congr rfl;intro u hu
 rw [←Equiv.sum_comp (swapEquiv N)]
 change (∑v:I N,quarticValue (T (swap k)) (T (swap l)) (T u) (T (swap v))*
   D a (swap u) (swap (swap v)))=_
 simp only [swap_swap]
 apply sum_congr rfl;intro v hv
 rw [mul_comm,show D a (swap u) v=D a v (swap u) from cubic_last_swap _ _ _]

lemma spo_Q_embed(hN:N≠0):spoPairQ N*embedD N=monicBridge N•embedD N:=by
 ext i a
 rcases i with ⟨k,l⟩
 simp only [Matrix.mul_apply,spoPairQ,embedD,Matrix.of_apply]
 rw [Fintype.sum_prod_type]
 change _= _ * D a (swap k) (swap l)
 rw [←actual_two_bridge hN a (swap k) (swap l)]
 unfold rawTwoBridge quarticTensor
 apply sum_congr rfl;intro u hu
 rw [←Equiv.sum_comp (swapEquiv N)]
 change (∑v:I N,spoValue (T (swap k)) (T (swap l)) (T u) (T (swap v))*
   D a (swap u) (swap (swap v)))=_
 simp only [swap_swap]
 apply sum_congr rfl;intro v hv
 rw [mul_comm,show D a (swap u) v=D a v (swap u) from cubic_last_swap _ _ _]

theorem actual_raw_adj_sector(hN:N≠0):
 rawPairQ N*adjPairProjector N=rawBridge N•adjPairProjector N:=by
 unfold adjPairProjector
 rw [Matrix.mul_smul,←Matrix.mul_assoc,raw_Q_embed hN,Matrix.smul_mul,smul_smul,smul_smul,mul_comm]

theorem actual_spo_adj_sector(hN:N≠0):
 spoPairQ N*adjPairProjector N=monicBridge N•adjPairProjector N:=by
 unfold adjPairProjector
 rw [Matrix.mul_smul,←Matrix.mul_assoc,spo_Q_embed hN,Matrix.smul_mul,smul_smul,smul_smul,mul_comm]

#print axioms raw_Q_embed
#print axioms spo_Q_embed
#print axioms actual_spo_adj_sector
end AdS5CFT4.Protected.CubicColor
