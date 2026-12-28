import AdS5CFT4.Protected.UniversalShortCubicGram

/-! Two actual derivative removals from each long state in a
(4,p,p) three-matrix Wick triangle. The short insertion has two
A† and two B fields. No assumed symmetry of long states or color
pairing beyond the genuine centered coordinate creation adjoint. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (centerDeriv lap)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_sum_left inner_sum_right)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def quarticL(e f:Edge N)(F:P N):PMulti N (Fin 3):=
 (slotTag (0:Fin 3) (centerXi e)*slotTag (0:Fin 3) (centerXi f))*multiSpread triB F
def quarticR(g h:Edge N)(G:P N):PMulti N (Fin 3):=
 (slotTag (1:Fin 3) (centerXi g)*slotTag (1:Fin 3) (centerXi h))*multiSpread triA G
def quartetPair(e f g h:Edge N)(F G:P N):ℂ:=Gaussian.inner (quarticL e f F) (quarticR g h G)

theorem quartetPair_hessian(e f g h:Edge N)(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0):
 quartetPair e f g h F G=Gaussian.inner (pderiv h (pderiv g F)) (pderiv f (pderiv e G)):=by
 unfold quartetPair quarticL quarticR centerXi
 rw [mul_assoc,slot_creation_adj,
  slot_lower_product (0:Fin 3) triA (by decide) _ _ _ (inactive_two_tags 0 1 1 (by decide) (by decide) _ _),projected_gradient_ground e G hg]
 rw [slot_creation_adj,
  slot_lower_product (0:Fin 3) triA (by decide) _ _ _ (inactive_two_tags 0 1 1 (by decide) (by decide) _ _),projected_gradient_ground f (pderiv e G) (ground_pderiv e G hg)]
 rw [←inner_conj,mul_assoc,slot_creation_adj,slot_lower_spread (1:Fin 3) triB (by decide),projected_gradient_ground g F hf]
 rw [slot_creation_adj,slot_lower_spread (1:Fin 3) triB (by decide),projected_gradient_ground h (pderiv g F) (ground_pderiv g F hf)]
 rw [inner_conj,multi_shared_pair triB triA 2 (by decide) (by decide) tri_overlap]

theorem full_mixed_hessian{p:ℕ}(F G:P N)(hf:F.IsHomogeneous p)(hp:0<p):
 (∑e:Edge N,∑f:Edge N,Gaussian.inner (pderiv f (pderiv e F)) (pderiv f (pderiv e G)))=
 (p:ℂ)*(p-1)*Gaussian.inner F G:=by
 simp_rw [mixed_euler_gram _ _ (hf.pderiv (i:=_)),←Finset.mul_sum]
 rw [mixed_euler_gram _ _ hf,Nat.cast_sub (by omega:1≤p)]
 push_cast;ring

def swapEdge(e:Edge N):Edge N:=(e.2,e.1)
def pairOfLaps(F G:P N):ℂ:=∑e:Edge N,∑g:Edge N,quartetPair e (swapEdge e) g (swapEdge g) F G
def pairOfHessians(F G:P N):ℂ:=∑e:Edge N,∑f:Edge N,quartetPair e f e f F G

def doubleShortQuartic(F G:P N):ℂ:=2*pairOfLaps F G+4*pairOfHessians F G

lemma lap_pair_sum(F:P N):lap F=∑e:Edge N,pderiv (swapEdge e) (pderiv e F):=by
 rw [Fintype.sum_prod_type]
 rfl

theorem actual_lap_pairs(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0):
 pairOfLaps F G=Gaussian.inner (lap F) (lap G):=by
 unfold pairOfLaps
 simp_rw [quartetPair_hessian _ _ _ _ F G hf hg,←inner_sum_left]
 rw [←inner_sum_right,←lap_pair_sum,←lap_pair_sum]

theorem actual_hessian_pairs{p:ℕ}(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0)(H:F.IsHomogeneous p)(hp:0<p):
 pairOfHessians F G=(p:ℂ)*(p-1)*Gaussian.inner F G:=by
 unfold pairOfHessians
 simp_rw [quartetPair_hessian _ _ _ _ F G hf hg]
 exact full_mixed_hessian F G H hp

theorem actual_doubleShort_quartic{p:ℕ}(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0)(H:F.IsHomogeneous p)(hp:0<p):
 doubleShortQuartic F G=2*Gaussian.inner (lap F) (lap G)+4*(p:ℂ)*(p-1)*Gaussian.inner F G:=by
 unfold doubleShortQuartic
 rw [actual_lap_pairs F G hf hg,actual_hessian_pairs F G hf hg H hp]
 ring

#print axioms quartetPair_hessian
#print axioms actual_doubleShort_quartic
end AdS5CFT4.Protected.OneBridge
