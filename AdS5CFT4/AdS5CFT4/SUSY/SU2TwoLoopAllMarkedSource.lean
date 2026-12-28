import AdS5CFT4.SUSY.SU2TwoLoopMarkedDerivative
/-! The literal normal-ordered BKS three-derivative source
on any length single trace is the sum of all ordered marked
cuts, with exact flavor delta weights and the real color
matrix contraction. This is the original coordinate derivative
operator, not a guessed spin-bit three-site rule. -/
noncomputable section
open Matrix Finset BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite

lemma sum_triples_commute {A B C D E F V:Type*}[Fintype A][Fintype B][Fintype C]
    [Fintype D][Fintype E][Fintype F][AddCommMonoid V](f:A→B→C→D→E→F→V):
    (∑a:A,∑b:B,∑c:C,∑d:D,∑e:E,∑j:F,f a b c d e j)=
      ∑d:D,∑e:E,∑j:F,∑a:A,∑b:B,∑c:C,f a b c d e j:=by
  have H:=Equiv.sum_comp (Equiv.prodComm (A×B×C) (D×E×F))
    (fun p:(D×E×F)×(A×B×C)=>f p.2.1 p.2.2.1 p.2.2.2 p.1.1 p.1.2.1 p.1.2.2)
  simpa only [Fintype.sum_prod_type,Equiv.prodComm_apply,Prod.swap] using H

lemma actual_d3_word {K N n:ℕ}(a b c:Fin K)(p q r:Ix N)(w:Fin n→Fin K):
    d3 a b c p q r (wordTrace (N:=N) w)=
      ∑i:Fin n,∑j:Fin n,∑k:Fin n,tripleWeight a b c w i j k • markedTrace ![p,q,r] (tripleMarked w i j k):=
  actual_triple_marked a b c ![p,q,r] w

def markedSew {K N n:ℕ}(C B:Mat N (Poly K N))(w:Fin n→MarkToken K):Poly K N:=
  ∑p:Ix N,∑q:Ix N,∑r:Ix N,core C B p q r*markedTrace ![p,q,r] w

theorem actual_U3_word {K N n:ℕ}(φ Z B:Fin K)(w:Fin n→Fin K):
    U3 φ Z B (wordTrace (N:=N) w)=
      ∑i:Fin n,∑j:Fin n,∑k:Fin n,tripleWeight φ Z B w i j k •
      markedSew (br (S φ) (S Z)) (S B) (tripleMarked w i j k):=by
  unfold U3 markedSew
  simp only [actual_d3_word,mul_sum,mul_smul_comm,smul_sum]
  exact sum_triples_commute _

theorem actual_U3_distinct {K N n:ℕ}(φ Z B:Fin K)(w:Fin n→Fin K):
    U3 φ Z B (wordTrace (N:=N) w)=
      ∑i:Fin n,∑j:Fin n,∑k:Fin n,if i≠j∧i≠k∧j≠k then
        (δ φ (w i)*δ Z (w j)*δ B (w k)) •
          markedSew (br (S φ) (S Z)) (S B) (tripleMarked w i j k)
      else 0:=by
  rw [actual_U3_word]
  simp only [triple_weight_exact,ite_smul,zero_smul]

#print axioms actual_d3_word
#print axioms actual_U3_word
#print axioms actual_U3_distinct
end AdS5CFT4.SUSY.SU2TwoLoop
