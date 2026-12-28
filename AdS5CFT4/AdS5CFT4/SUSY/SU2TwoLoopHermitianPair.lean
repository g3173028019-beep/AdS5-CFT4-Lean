import AdS5CFT4.SUSY.SU2TwoLoopHermitianEntries
import AdS5CFT4.SUSY.SU2TwoLoopPairVertex
/-! Hermitian color packet of the actual U2 term in BKS.
This also treats the Q4 two-derivative piece by its previously
verified independent adjoint Casimir read. -/
noncomputable section
open Matrix Finset BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
abbrev Pair (N:ℕ):=Ix N × Ix N
def color2 {N:ℕ}(o i:Pair N):ℂ:=
  kappa (br (E o.1:Mat N ℂ) (E o.2)) i.1 i.2
lemma br_flip {R:Type*}[CommRing R]{N:ℕ}(A B:Mat N R):br B A= -br A B:=by
  unfold br;abel
lemma color2_sym {N:ℕ}(o i:Pair N):color2 o i=color2 i o:=by
  unfold color2 kappa
  rw [←Matrix.trace_transpose (br (E o.1:Mat N ℂ) (E o.2)*br (E (d i.1)) (E (d i.2))),
    Matrix.transpose_mul,br_t,br_t,E_trans,E_trans,E_trans,E_trans,d_d,d_d]
  rw [br_flip (E i.1) (E i.2),br_flip (E (d o.1)) (E (d o.2)),neg_mul,Matrix.mul_neg,neg_neg]
lemma color2_real {N:ℕ}(o i:Pair N):(starRingEnd ℂ) (color2 o i)=color2 o i:=by
  unfold color2 kappa
  rw [AddMonoidHom.map_trace,Matrix.map_mul]
  simp only [br_map,E_conj]
  all_goals first | exact map_add (starRingEnd ℂ) | exact map_sub (starRingEnd ℂ) | exact map_mul (starRingEnd ℂ) | exact map_zero (starRingEnd ℂ)
lemma color2_mapC {K N:ℕ}(o i:Pair N):
    kappa (br (E o.1:Mat N (Poly K N)) (E o.2)) i.1 i.2=C (color2 o i):=by
  unfold kappa color2
  simp only [E_mapC,←br_map]
  rw [←Matrix.map_mul,←AddMonoidHom.map_trace]
  all_goals first | rfl | exact map_add (C:ℂ→+*Poly K N) | exact map_sub (C:ℂ→+*Poly K N) | exact map_mul (C:ℂ→+*Poly K N) | exact map_zero (C:ℂ→+*Poly K N)
lemma pair_trace_jacobi {R:Type*}[CommRing R]{N:ℕ}(A B P Q:Mat N R):
    trace (br A B*br P Q)=trace (br A P*br B Q)-trace (br A Q*br B P):=by
  rw [trace_br_first A B,trace_br_first A P,trace_br_first A Q,←Matrix.trace_sub,←mul_sub]
  congr 2
  unfold br
  noncomm_ring
lemma color2_split {N:ℕ}(o i:Pair N):
    color2 o i=color o.1 o.2 i.1 i.2-color o.1 o.2 i.2 i.1:=by
  unfold color2 kappa color
  exact pair_trace_jacobi _ _ _ _
theorem core2_entries {K N:ℕ}(φ θ:Fin K)(p q:Ix N):
    kappa (br (S (N:=N) φ) (S θ)) p q =
      ∑a:Ix N,∑b:Ix N,X (φ,a)*X (θ,b)*C (color2 (a,b) (p,q)):=by
  unfold kappa
  rw [pair_trace_jacobi,←coeff_S,←coeff_S,coefficient_entries,coefficient_entries]
  simp only [color2_split,map_sub,mul_sub,Finset.sum_sub_distrib]
theorem U2_entries{K N:ℕ}(φ θ:Fin K)(P:Poly K N):
    U2 φ θ P=∑i:Pair N,∑o:Pair N,color2 o i • mono (φ,o.1) (θ,o.2) (φ,i.1) (θ,i.2) P:=by
  unfold U2
  simp_rw [sum2_read (ι:=Ix N)]
  simp only [core2_entries,Finset.sum_mul,MvPolynomial.smul_eq_C_mul,mono]
  apply Finset.sum_congr rfl;intro p _
  apply Finset.sum_congr rfl;intro q _
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  ring
#print axioms color2_sym
#print axioms color2_real
#print axioms U2_entries
end AdS5CFT4.SUSY.SU2TwoLoop
