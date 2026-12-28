import AdS5CFT4.Protected.BoundaryTTFrame

/-! Actual four-dimensional curvature of the original TT
volume-preserving metric from orthonormal frame Koszul and
non-coordinate bracket. The full curvature tensor, Ricci,
and true Weyl norm are finite component contractions. This
is not replacing boundary Weyl² by a guessed fourth-derivative
kinetic term. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryTT
open Real Matrix Finset
open scoped BigOperators

def frameGammaDerivative(d:ℝ)(i j k l:I):ℝ:=δ i 1*Γ d j k l
lemma actual_frameGammaDerivative(p:ℝ→ℝ)(x d:ℝ)(H:HasDerivAt p d x)(i j k l:I):
    frameGammaDerivative d i j k l=δ i 1*deriv (fun s=>Γ (p s) j k l) x:=by
  rw [frameGammaDerivative,(Γ_jet p x d H j k l).deriv]

def curvature(p d:ℝ)(i j k l:I):ℝ:=frameGammaDerivative d i j k l-frameGammaDerivative d j i k l+
    ∑m:I,(Γ p j k m*Γ p i m l-Γ p i k m*Γ p j m l-bracketSign p i j m*Γ p m k l)
def wedge(a b i j:I):ℝ:=δ i a*δ j b-δ i b*δ j a
def K12(p d:ℝ):ℝ:= -d/2-p^2/4
def K13(p d:ℝ):ℝ:= d/2-p^2/4
def K23(p:ℝ):ℝ:=p^2/4

def expectedRiemann(p d:ℝ)(i j k l:I):ℝ:= -K12 p d*wedge 1 2 i j*wedge 1 2 k l-
    K13 p d*wedge 1 3 i j*wedge 1 3 k l-K23 p*wedge 2 3 i j*wedge 2 3 k l
lemma curvature_first_skew(p d:ℝ)(i j k l:I):curvature p d i j k l= -curvature p d j i k l:=by
  unfold curvature
  have E:(∑m:I,(Γ p j k m*Γ p i m l-Γ p i k m*Γ p j m l-bracketSign p i j m*Γ p m k l))=
    -(∑m:I,(Γ p i k m*Γ p j m l-Γ p j k m*Γ p i m l-bracketSign p j i m*Γ p m k l)):=by
    rw [←Finset.sum_neg_distrib]
    apply sum_congr rfl;intro m _;rw [bracket_skew p j i m];ring
  rw [E];ring
lemma derivative_skew(p:ℝ)(i j k l:I):frameGammaDerivative p i j k l= -frameGammaDerivative p i j l k:=by
  unfold frameGammaDerivative;rw [metricCompatible p j k l];ring
lemma curvature_last_skew(p d:ℝ)(i j k l:I):curvature p d i j k l= -curvature p d i j l k:=by
  unfold curvature
  have E:(∑m:I,(Γ p j k m*Γ p i m l-Γ p i k m*Γ p j m l-bracketSign p i j m*Γ p m k l))=
    -(∑m:I,(Γ p j l m*Γ p i m k-Γ p i l m*Γ p j m k-bracketSign p i j m*Γ p m l k)):=by
    rw [←Finset.sum_neg_distrib]
    apply sum_congr rfl;intro m _
    rw [metricCompatible p j l m,metricCompatible p i m k,metricCompatible p i l m,metricCompatible p j m k,metricCompatible p m l k]
    ring
  rw [E,derivative_skew d i j k l,derivative_skew d j i k l];ring
lemma wedge_skew(a b i j:I):wedge a b i j= -wedge a b j i:=by unfold wedge;ring
lemma expected_first_skew(p d:ℝ)(i j k l:I):expectedRiemann p d i j k l= -expectedRiemann p d j i k l:=by
  unfold expectedRiemann;rw [wedge_skew 1 2 i j,wedge_skew 1 3 i j,wedge_skew 2 3 i j];ring
lemma expected_last_skew(p d:ℝ)(i j k l:I):expectedRiemann p d i j k l= -expectedRiemann p d i j l k:=by
  unfold expectedRiemann;rw [wedge_skew 1 2 k l,wedge_skew 1 3 k l,wedge_skew 2 3 k l];ring
set_option maxHeartbeats 1200000 in
lemma ordered_Riemann(p d:ℝ)(i j k l:I)(hij:i<j)(hkl:k<l):curvature p d i j k l=expectedRiemann p d i j k l:=by
  fin_cases i <;>fin_cases j <;>norm_num at hij <;>fin_cases k <;>fin_cases l <;>norm_num at hkl <;>
    norm_num [curvature,frameGammaDerivative,Γ,bracketSign,speed,δ,wedge,expectedRiemann,K12,K13,K23,Fin.sum_univ_succ] <;>ring
lemma ordered_first_Riemann(p d:ℝ)(i j k l:I)(hij:i<j):curvature p d i j k l=expectedRiemann p d i j k l:=by
  rcases lt_trichotomy k l with h|h|h
  · exact ordered_Riemann p d i j k l hij h
  · subst l;linarith [curvature_last_skew p d i j k k,expected_last_skew p d i j k k]
  · rw [curvature_last_skew p d i j k l,expected_last_skew p d i j k l,ordered_Riemann p d i j l k hij h]
theorem actual_Riemann(p d:ℝ)(i j k l:I):curvature p d i j k l=expectedRiemann p d i j k l:=by
  rcases lt_trichotomy i j with h|h|h
  · exact ordered_first_Riemann p d i j k l h
  · subst j;linarith [curvature_first_skew p d i i k l,expected_first_skew p d i i k l]
  · rw [curvature_first_skew p d i j k l,expected_first_skew p d i j k l,ordered_first_Riemann p d j i k l h]
#print axioms actual_Riemann
end AdS5CFT4.Protected.BoundaryTT
