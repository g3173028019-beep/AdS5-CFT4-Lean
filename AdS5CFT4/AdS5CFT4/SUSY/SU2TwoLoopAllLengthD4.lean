import AdS5CFT4.SUSY.SU2TwoLoopThreeGapRead
import AdS5CFT4.SUSY.SU2TwoLoopSourceRead
/-! Actual arbitrary-length single-trace BKS SU(2) two-loop
normal-ordered operator, with every three-derivative color
sum replaced by explicit spectator gap products and the
actual signed one/three-trace color sewing. The remaining
quadratic term is the previously verified -2N D2 for EVERY
polynomial. No all-multitrace spin-bit equivalence is assumed. -/
noncomputable section
open Matrix Finset BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
structure CyclicGaps (K:ℕ) where
  reverseOrder:Bool
  g1:List (Fin K)
  g2:List (Fin K)
  g3:List (Fin K)
def gapDataRead {K N:ℕ}(C B:Mat N (Poly K N))(g:CyclicGaps K):Poly K N:=
  sewnGap C B g.reverseOrder g.g1 g.g2 g.g3

theorem exists_actual_gaps {K n:ℕ}(w:Fin n→Fin K)(i j k:Fin n)
    (H:i≠j∧i≠k∧j≠k):
    ∃g:CyclicGaps K,∀(N:ℕ)(C B:Mat N (Poly K N)),
      markedSew C B (tripleMarked w i j k)=gapDataRead C B g:=by
  obtain ⟨rev,g1,g2,g3,_,E⟩:=actual_three_gap_sew (tripleMarked w i j k)
    (triple_marker_permutation w i j k H.1 H.2.1 H.2.2)
  exact ⟨⟨rev,g1,g2,g3⟩,E⟩

def actualGaps {K n:ℕ}(w:Fin n→Fin K)(i j k:Fin n)(H:i≠j∧i≠k∧j≠k):CyclicGaps K:=
  Classical.choose (exists_actual_gaps w i j k H)
lemma actual_gaps_read {K N n:ℕ}(w:Fin n→Fin K)(i j k:Fin n)(H:i≠j∧i≠k∧j≠k)
    (C B:Mat N (Poly K N)):
    markedSew C B (tripleMarked w i j k)=gapDataRead C B (actualGaps w i j k H) :=
  Classical.choose_spec (exists_actual_gaps w i j k H) N C B

def allGapRead {K N n:ℕ}(φ Z B:Fin K)(w:Fin n→Fin K):Poly K N:=
  ∑i:Fin n,∑j:Fin n,∑k:Fin n,if H:i≠j∧i≠k∧j≠k then
    (δ φ (w i)*δ Z (w j)*δ B (w k)) •
      gapDataRead (br (S φ) (S Z)) (S B) (actualGaps w i j k H)
    else 0

theorem actual_U3_gaps {K N n:ℕ}(φ Z B:Fin K)(w:Fin n→Fin K):
    U3 φ Z B (wordTrace (N:=N) w)=allGapRead φ Z B w:=by
  rw [actual_U3_distinct]
  unfold allGapRead
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  by_cases H:i≠j∧i≠k∧j≠k
  · rw [if_pos H,dif_pos H,actual_gaps_read w i j k H]
  · rw [if_neg H,dif_neg H]

theorem actual_D4_word {N n:ℕ}(w:Fin n→Fin 2):
    D4 (wordTrace (N:=N) w)= -2*allGapRead 0 1 1 w-2*allGapRead 0 1 0 w-
        2*(N:Poly 2 N)*D2 0 1 (wordTrace w):=by
  rw [D4,actual_U3_gaps,actual_U3_gaps,Q4_read]
  ring

theorem gap_color_routes {K N:ℕ}(C B:Mat N (Poly K N))(g:CyclicGaps K):
    let X:=fieldProduct (N:=N) g.g1
    let Y:=fieldProduct (N:=N) g.g2
    let Z:=fieldProduct (N:=N) g.g3
    gapDataRead C B g=if g.reverseOrder then
      -(J (B*C*Y) Z X-J (C*Y) Z (X*B)-J (B*Y) Z (X*C)+J Y Z (X*C*B))
      else J (B*C*Z) X Y-J (C*Z) X (Y*B)-J (B*Z) X (Y*C)+J Z X (Y*C*B) :=by
  dsimp
  unfold gapDataRead sewnGap
  simp_rw [single_sewing]

#print axioms actual_U3_gaps
#print axioms actual_D4_word
#print axioms gap_color_routes
end AdS5CFT4.SUSY.SU2TwoLoop
