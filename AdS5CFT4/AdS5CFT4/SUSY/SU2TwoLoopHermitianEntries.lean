import AdS5CFT4.SUSY.SU2TwoLoopHermitianColor
import AdS5CFT4.SUSY.SU2TwoLoopTraceVertex
/-! Read all six actual color coordinates of the BKS U3
vertex, rather than assigning an abstract Gram to the
trace-label space. Independent centering of creator
matrices disappears in the physical commutators. -/
noncomputable section
open Matrix Finset BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
variable {R:Type*}[CommRing R]
lemma br_center_left {N:ℕ}(A B:Mat N R)(c:R):
    br (A-c • (1:Mat N R)) B=br A B:=by
  unfold br
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one]
  abel
lemma br_center_right {N:ℕ}(A B:Mat N R)(c:R):
    br A (B-c • (1:Mat N R))=br A B:=by
  unfold br
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one]
  abel
lemma br_sum_left {ι:Type*}{N:ℕ}(s:Finset ι)(A:ι→Mat N R)(B:Mat N R):
    br (∑i∈s,A i) B=∑i∈s,br (A i) B:=by
  unfold br;rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
lemma br_sum_right {ι:Type*}{N:ℕ}(s:Finset ι)(A:Mat N R)(B:ι→Mat N R):
    br A (∑i∈s,B i)=∑i∈s,br A (B i):=by
  unfold br;rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
lemma br_smul_left {N:ℕ}(c:R)(A B:Mat N R):br (c • A) B=c • br A B:=by
  unfold br;rw [smul_mul_assoc,mul_smul_comm,smul_sub]
lemma br_smul_right {N:ℕ}(c:R)(A B:Mat N R):br A (c • B)=c • br A B:=by
  unfold br;rw [smul_mul_assoc,mul_smul_comm,smul_sub]

theorem core3_entries {K N:ℕ}(φ θ B:Fin K)(p q r:Ix N):
    core (br (S (N:=N) φ) (S θ)) (S B) p q r=
      ∑a:Ix N,∑b:Ix N,∑c:Ix N,
        X (φ,a)*X (θ,b)*X (B,c)*C (color3 (a,b,c) (p,q,r)):=by
  unfold core
  simp only [S,br_center_left,br_center_right]
  rw [show br (SL2Finite.Z (N:=N) φ) (SL2Finite.Z θ)=
      ∑a:Ix N,∑b:Ix N,(X (θ,b):Poly K N) • ((X (φ,a):Poly K N) • br (E a:Mat N (Poly K N)) (E b)) by
    rw [Z_span φ,Z_span θ,br_sum_left]
    apply Finset.sum_congr rfl;intro a _
    simp only [br_smul_left,br_sum_right,br_smul_right,Finset.smul_sum]]
  simp only [br_sum_left,br_smul_left,Z_span B,br_sum_right,br_smul_right,
    Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro b _
  apply Finset.sum_congr rfl;intro c _
  change X (B,c)*(X (θ,b)*(X (φ,a)*core
    (br (E a:Mat N (Poly K N)) (E b)) (E c) p q r))=_
  rw [color3_mapC (K:=K) (a,b,c) (p,q,r)]
  ring

def mono3 {α:Type*}(a b c d e f:α)(P:MvPolynomial α ℂ):MvPolynomial α ℂ:=
  X a*(X b*(X c*(pderiv f (pderiv e (pderiv d P)))))

lemma sum3_read {ι γ:Type*}[Fintype ι][AddCommMonoid γ](f:ι×ι×ι→γ):
    (∑x,f x)=∑p:ι,∑q:ι,∑r:ι,f (p,q,r):=by simp only [Fintype.sum_prod_type]

theorem U3_entries {K N:ℕ}(φ θ B:Fin K)(P:Poly K N):
    U3 φ θ B P=
      ∑i:Triple N,∑o:Triple N,color3 o i • mono3
        (φ,o.1) (θ,o.2.1) (B,o.2.2) (φ,i.1) (θ,i.2.1) (B,i.2.2) P:=by
  unfold U3
  simp_rw [sum3_read (ι:=Ix N)]
  simp only [core3_entries,Finset.sum_mul,MvPolynomial.smul_eq_C_mul,mono3,d3]
  apply Finset.sum_congr rfl;intro p _
  apply Finset.sum_congr rfl;intro q _
  apply Finset.sum_congr rfl;intro r _
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  apply Finset.sum_congr rfl;intro c _
  ring

#print axioms core3_entries
#print axioms U3_entries
end AdS5CFT4.SUSY.SU2TwoLoop
