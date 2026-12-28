import AdS5CFT4.Protected.QuarticLoopAdjointEigen
import AdS5CFT4.Protected.QuarticLoopAdjointMark
/-! Selected genuine m=2 weight-four one-loop color channel.
The pure adjoint projector is inserted on all four two-slot
links of the A1 cycle. The two commutators act on literal first
slots of opposite links; their internal compression is derived,
and four independent vertices supply the fourth eigenvalue power. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
open scoped Classical
variable {N:ℕ}

lemma embedded_pair_symmetric(i j a:I N):
 embedD N (i,j) a=embedD N (j,i) a:=cubic_last_swap _ _ _

theorem projector_mark_trace(hN:3≤N)(B C:M N):
 trace (adjPairProjector N*markedFirst B*adjPairProjector N*adjPairProjector N*
  markedFirst C*adjPairProjector N)=(1/4:ℂ)*trace (adjAct B*adjAct C):=by
 let P:=adjPairProjector N
 let D:=embedD N
 let R:=readD N
 let L:=markedFirst B
 let K:=markedFirst C
 have hp:P*P=P:=adjPair_idempotent hN
 have H:N≠0:=by omega
 change trace (P*L*P*P*K*P)=_
 have E:P*L*P*P*K*P=P*L*(P*P)*K*P:=by simp [Matrix.mul_assoc]
 rw [E,hp,trace_mul_comm _ P]
 have F:P*(P*L*P*K)=(P*P)*L*P*K:=by simp [Matrix.mul_assoc]
 rw [F,hp]
 unfold P adjPairProjector
 simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul]
 have G:embedD N*readD N*L*(embedD N*readD N)*K= D*(R*L*D*R*K):=by simp [D,R,Matrix.mul_assoc]
 rw [G,trace_mul_comm]
 have J:(R*L*D*R*K)*D=(R*L*D)*(R*K*D):=by simp [Matrix.mul_assoc]
 rw [J]
 change ((factor2 N)⁻¹*(factor2 N)⁻¹)*trace
   ((readD N*markedFirst B*embedD N)*(readD N*markedFirst C*embedD N))=_
 rw [read_mark_embed H,read_mark_embed H,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul]
 field_simp [c2_ne hN]
 ring

def adjLoop(N:ℕ)(Q:Matrix (PI N) (PI N) ℂ):ℂ:=
 let W:=Q*adjPairProjector N
 ∑b:I N,trace (W*markedFirst (T b)*W*W*markedFirst (T (swap b))*W)

theorem projected_loop_exact{N:ℕ}(hN:3≤N)(Q:Matrix (PI N) (PI N) ℂ)(lam:ℂ)
 (H:Q*adjPairProjector N=lam•adjPairProjector N):
 adjLoop N Q=lam^4*(1/4)*(2*(N:ℂ)*((N:ℂ)^2-1)):=by
 unfold adjLoop
 dsimp only
 rw [H]
 simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul]
 calc
   _ = ∑b:I N,lam^4*(1/4)*trace (adjAct (T b)*adjAct (T (swap b))) := by
     apply sum_congr rfl
     intro b hb
     rw [projector_mark_trace hN]
     ring
   _ = _ := by
     simp_rw [←mul_sum,←exchange_trace]
     change lam^4*(1/4)*contractedExchange N=_
     rw [actual_contracted_exchange (by omega)]

theorem raw_selected_loop{N:ℕ}(hN:3≤N):
 adjLoop N (rawPairQ N)=(rawBridge N)^4*(1/4)*(2*(N:ℂ)*((N:ℂ)^2-1)):=
 projected_loop_exact hN _ _ (actual_raw_adj_sector (by omega))

theorem spo_selected_loop{N:ℕ}(hN:3≤N):
 adjLoop N (spoPairQ N)=(monicBridge N)^4*(1/4)*(2*(N:ℂ)*((N:ℂ)^2-1)):=
 projected_loop_exact hN _ _ (actual_spo_adj_sector (by omega))

#print axioms projector_mark_trace
#print axioms raw_selected_loop
#print axioms spo_selected_loop
end AdS5CFT4.Protected.CubicColor
