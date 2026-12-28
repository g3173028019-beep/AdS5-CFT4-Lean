import AdS5CFT4.Protected.Mixed3344MonicBridge

/-! The previous trace of operators is exactly the original two-bridge
cubic/quartic color contraction. Both polarized quartic slots are
compressed using the same trace projection as the actual field. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
variable {N:ℕ}

def unflat(x:I N→ℂ):M N:=Matrix.of (fun i j=>x (i,j))
def quarticTensor(i j k l:I N):ℂ:=spoValue (T i) (T j) (T k) (T l)
def compressedSPO(B C:M N):E N:=traceless N*spoJ B C*traceless N

lemma flat_unflat(x:I N→ℂ):flat (unflat x)=x:=by funext i;rcases i;rfl

lemma compressed_spo_entry(B C:M N)(i j:I N):compressedSPO B C i j=spoValue B C (T j) (T (swap i)):=by
 let X:=unflat (spoJ B C*ᵥflat (T j))
 have H:compressedSPO B C*ᵥflat (unit j)=flat (centeredMatrix X):=by
  rw [compressedSPO,←mulVec_mulVec,←mulVec_mulVec,traceless_vec]
  change traceless N*ᵥ(spoJ B C*ᵥflat (T j))=_
  rw [←show flat X=spoJ B C*ᵥflat (T j) from flat_unflat _,traceless_vec]
 have E:=congrFun H i
 rw [flat_unit,mulVec_single_one] at E
 change compressedSPO B C i j=centeredMatrix X i.1 i.2 at E
 rw [E,←trace_dual_center,trace_mul_comm,←trace_dot]
 change flat (T (swap i))ᵀ⬝ᵥflat X=_
 rw [show flat X=spoJ B C*ᵥflat (T j) from flat_unflat _,spo_action]

lemma compressed_trace_spo(hN:N≠0)(A B C:M N):
 trace (projected A*compressedSPO B C)=trace (projected A*spoJ B C):=by
 let P:=traceless N
 have hp:P*P=P:=trace_projector_idem hN
 unfold projected compressedSPO
 change trace ((P*Jordan A*P)*(P*spoJ B C*P))=_
 have E:(P*Jordan A*P)*(P*spoJ B C*P)=(P*Jordan A)*(P*P)*spoJ B C*P:=by noncomm_ring
 rw [E,hp,trace_mul_comm _ P]
 have H:P*(P*Jordan A*P*spoJ B C)=(P*P)*Jordan A*P*spoJ B C:=by noncomm_ring
 rw [H,hp]

def rawTwoBridge(i j k:I N):ℂ:=∑u:I N,∑v:I N,D i v (swap u)*quarticTensor j k u (swap v)

theorem actual_two_bridge(hN:N≠0)(i j k:I N):rawTwoBridge i j k=monicBridge N*D i j k:=by
 have H:rawTwoBridge i j k=trace (projected (T i)*compressedSPO (T j) (T k)):=by
  simp only [rawTwoBridge,trace,diag_apply,Matrix.mul_apply,projected_entry,compressed_spo_entry,D,quarticTensor]
 rw [H,compressed_trace_spo hN,projected_monic hN _ _ _ (T_trace hN _) (T_trace hN _) (T_trace hN _),D]

/-- Both color connected cubic–quartic pairs leave a symmetric cubic
with one cubic and two quartic residual lines. The measured tensor norm
is not inferred by fitting the known three-point coefficient. -/
def mixedDoubleNetwork(N:ℕ):ℂ:=∑i:I N,∑j:I N,∑k:I N,rawTwoBridge i k (swap j)*rawTwoBridge (swap i) j (swap k)

theorem mixed_double_network(hN:N≠0):mixedDoubleNetwork N=(monicBridge N)^2*colorNorm N:=by
 unfold mixedDoubleNetwork
 simp_rw [actual_two_bridge hN]
 have H(i j k:I N):monicBridge N*D i k (swap j)*(monicBridge N*D (swap i) j (swap k))=
   (monicBridge N)^2*(D i k (swap j)*D (swap i) j (swap k)):=by ring
 simp_rw [H,←mul_sum]
 rfl

#print axioms compressed_spo_entry
#print axioms actual_two_bridge
#print axioms mixed_double_network
end AdS5CFT4.Protected.CubicColor
