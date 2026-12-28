import AdS5CFT4.Protected.CubicLoopAdjointExchange
import AdS5CFT4.Protected.Mixed3344BridgeEntries
/-! The actual cubic invariant embeds the traceless adjoint into
the symmetric pair of adjoints. Its paired left inverse and
idempotent are derived using the full ordinary matrix-unit
projected metric, not representation dimension arguments. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
open scoped Classical
variable {N:ℕ}

abbrev PI(N:ℕ):=I N×I N
def embedD(N:ℕ):Matrix (PI N) (I N) ℂ:=Matrix.of fun i a=>D a (swap i.1) (swap i.2)
def readD(N:ℕ):Matrix (I N) (PI N) ℂ:=Matrix.of fun a i=>D (swap a) i.1 i.2

lemma center_fixed(A:M N)(h:trace A=0):centeredMatrix A=A:=by simp [centeredMatrix,h]

lemma trace_dual_expansion(A:M N)(h:trace A=0):
 (∑i:I N,trace (A*T (swap i))•T i)=A:=by
 simp_rw [trace_dual_center,center_fixed A h]
 rw [←actual_color_expansion,center_fixed A h]

theorem read_embed_pair(hN:N≠0):readD N*embedD N=factor2 N•traceless N:=by
 ext a b
 simp only [Matrix.mul_apply,readD,embedD,Matrix.of_apply]
 rw [Fintype.sum_prod_type]
 change plainPair (T (swap a)) (T b)=factor2 N*traceless N a b
 rw [plain_pair_actual hN _ _ (T_trace hN _) (T_trace hN _),traceless_entry hN,trace_mul_comm]

theorem embed_center(hN:N≠0):embedD N*traceless N=embedD N:=by
 ext i a
 simp only [Matrix.mul_apply,embedD,Matrix.of_apply,traceless_entry hN,D]
 have E:=trace_dual_expansion (T a) (T_trace hN a)
 have H:=congrArg (fun B:M N=>cubic B (T (swap i.1)) (T (swap i.2))) E
 rw [cubic_sum_first] at H
 simp_rw [cubic_smul_first] at H
 simpa [mul_comm] using H

lemma c2_ne{N:ℕ}(hN:3≤N):factor2 N≠0:=by
 obtain ⟨A,_,C⟩:=rank_factors hN
 unfold factor2
 exact div_ne_zero C (mul_ne_zero (by norm_num) A)

def adjPairProjector(N:ℕ):Matrix (PI N) (PI N) ℂ:=(factor2 N)⁻¹•(embedD N*readD N)

theorem adjPair_idempotent{N:ℕ}(hN:3≤N):adjPairProjector N*adjPairProjector N=adjPairProjector N:=by
 have H:N≠0:=by omega
 unfold adjPairProjector
 rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
 have E:(embedD N*readD N)*(embedD N*readD N)=embedD N*(readD N*embedD N)*readD N:=by simp [Matrix.mul_assoc]
 rw [E,read_embed_pair H,Matrix.mul_smul,embed_center H,Matrix.smul_mul,smul_smul]
 rw [show (factor2 N)⁻¹*(factor2 N)⁻¹*factor2 N=(factor2 N)⁻¹ by field_simp [c2_ne hN]]

theorem adjPair_fixes_embed{N:ℕ}(hN:3≤N):adjPairProjector N*embedD N=embedD N:=by
 have H:N≠0:=by omega
 rw [adjPairProjector,Matrix.smul_mul,Matrix.mul_assoc,read_embed_pair H,Matrix.mul_smul,smul_smul,embed_center H]
 simp [c2_ne hN]

/-- The trace of the genuine idempotent is the adjoint rank, not
the dimension of the full symmetric pair space. -/
theorem adjPair_rank{N:ℕ}(hN:3≤N):trace (adjPairProjector N)=(N:ℂ)^2-1:=by
 have H:N≠0:=by omega
 rw [adjPairProjector,trace_smul,trace_mul_comm,read_embed_pair H,trace_smul,trace_traceless H,smul_smul]
 simp [c2_ne hN]

#print axioms read_embed_pair
#print axioms adjPair_idempotent
#print axioms adjPair_rank
end AdS5CFT4.Protected.CubicColor
