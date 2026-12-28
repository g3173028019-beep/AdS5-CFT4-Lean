import AdS5CFT4.Perturbative.BESPhysicalParity
import AdS5CFT4.Perturbative.BETHEFiniteGRapidityGaudin

/-! Exact parity reduction of the actual finite-g two-magnon SU2
Gaudin derivative, not just its determinant. The complete BES term
is used in the physical logarithmic phase and all derivatives are
the previously measured real Fréchet maps. At the positive opposite
physical chart and sufficiently long L, the genuine rapidity
paired blocks have a positive ratio. No finite-volume norm theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Set
open scoped Topology

theorem pairAngle_exchange(g p q:ℝ):
    pairAngle g (q,p)= -pairAngle g (p,q):=by
  unfold pairAngle
  simp only
  rw [show rapidity g q-rapidity g p= -(rapidity g p-rapidity g q) by ring,
    div_neg,arctan_neg,theta_exchange]
  ring

theorem pairAngle_flip(g p q:ℝ):
    pairAngle g (-p,-q)= -pairAngle g (p,q):=by
  unfold pairAngle
  simp only [rapidity_odd,theta_flip]
  rw [show -rapidity g p- -rapidity g q= -(rapidity g p-rapidity g q) by ring,
    div_neg,arctan_neg]
  ring

theorem pairAngle_reflect(g p q:ℝ):
    pairAngle g (-q,-p)=pairAngle g (p,q):=by
  rw [pairAngle_flip,pairAngle_exchange,neg_neg]

def negSwap:(ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem reflect_fixed(p:ℝ):negSwap (p,-p)=(p,-p):=by simp [negSwap]

theorem derivative_pair_parity {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G)(P0:0<p):
    fderiv ℝ (pairAngle g) (p,-p) (1,0)= -fderiv ℝ (pairAngle g) (p,-p) (0,1):=by
  let z:ℝ×ℝ:=(p,-p)
  let d:=fderiv ℝ (pairAngle g) z
  have D:HasFDerivAt (pairAngle g) d (negSwap z):=by
    rw [show negSwap z=z from reflect_fixed p]
    exact (pairAngle_differentiable H P P0).hasFDerivAt
  have E:=D.comp z negSwap.hasFDerivAt
  have F:pairAngle g ∘ (⇑negSwap)=pairAngle g:=by
    funext x
    exact pairAngle_reflect g x.1 x.2
  rw [F] at E
  have J:d=d.comp negSwap:=E.fderiv
  have U:=congrArg (fun f:(ℝ×ℝ)→L[ℝ]ℝ=>f (1,0)) J
  change d (1,0)=d (negSwap (1,0)) at U
  rw [show negSwap (1,0)=(0,-1) by simp [negSwap],
    show ((0,-1):ℝ×ℝ)= -((0,1):ℝ×ℝ) by simp,map_neg] at U
  exact U

theorem momentum_paired_blocks {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G)(P0:0<p)(L:ℕ):
    (fderiv ℝ (twoCounts g L) (p,-p) (1,1)).1=(L:ℝ) ∧
    (fderiv ℝ (twoCounts g L) (p,-p) (1,-1)).1=
      (L:ℝ)-deriv (scatteringAngle g) p:=by
  let d:=fderiv ℝ (pairAngle g) (p,-p)
  have D:HasFDerivAt (pairAngle g) d (p,-p):=(pairAngle_differentiable H P P0).hasFDerivAt
  have A:=(((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=(p,-p))).const_mul (L:ℝ)).sub D
  have B:=(((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=(p,-p))).const_mul (L:ℝ)).add D
  have F:HasFDerivAt (twoCounts g L) _ (p,-p):=A.prodMk B
  have E:d (1,0)= -d (0,1):=derivative_pair_parity H P P0
  have J:d (1,1)=0:=by
    rw [show ((1,1):ℝ×ℝ)=(1,0)+(0,1) by norm_num,map_add,E]
    ring
  rw [F.fderiv,←pair_direction_derivative H P P0]
  simp [d] 
  exact J

def pairedPlus(g p:ℝ)(L:ℕ)(S:sin (p/2)≠0)(T:sin (-p/2)≠0):ℝ:=
  (fderiv ℝ (rapidityCounts g p L S T) (uPair g p) (1,1)).1
def pairedMinus(g p:ℝ)(L:ℕ)(S:sin (p/2)≠0)(T:sin (-p/2)≠0):ℝ:=
  (fderiv ℝ (rapidityCounts g p L S T) (uPair g p) (1,-1)).1

theorem actual_rapidity_paired_blocks {g G p:ℝ}(H:|g| ≤ G)
    (P:p∈pairChart G)(P0:0<p)(L:ℕ)(K:totalCap g<(L:ℝ))
    (S:sin (p/2)≠0)(T:sin (-p/2)≠0):
    pairedPlus g p L S T=(L:ℝ)/uSlope g p ∧
    pairedMinus g p L S T=((L:ℝ)-deriv (scatteringAngle g) p)/uSlope g p:=by
  let M:=fderiv ℝ (twoCounts g L) (p,-p)
  have D0:HasFDerivAt (twoCounts g L) M (inversePair g p S T (uPair g p)):=by
    rw [inversePair_point]
    exact (actual_positive_gaudin H P P0 L K).1.hasFDerivAt
  have B:HasFDerivAt (rapidityCounts g p L S T) (M.comp (inverseD g p)) (uPair g p):=
    D0.comp (uPair g p) (inversePair_derivative g p S T)
  have E:inverseD g p (1,1)=(uSlope g p)⁻¹ • ((1,1):ℝ×ℝ):=by simp [inverseD,uSlope_even]
  have F:inverseD g p (1,-1)=(uSlope g p)⁻¹ • ((1,-1):ℝ×ℝ):=by simp [inverseD,uSlope_even]
  obtain ⟨J,Q⟩:=momentum_paired_blocks H P P0 L
  unfold pairedPlus pairedMinus
  rw [B.fderiv]
  change (M (inverseD g p (1,1))).1=_ ∧ (M (inverseD g p (1,-1))).1=_
  rw [E,F,map_smul,map_smul]
  simp only [Prod.smul_fst,smul_eq_mul]
  rw [show (M (1,1)).1=(L:ℝ) from J,show (M (1,-1)).1=(L:ℝ)-deriv (scatteringAngle g) p from Q]
  constructor <;>ring

theorem actual_paired_positive_ratio {g G p:ℝ}(H:|g| ≤ G)(P:p∈pairChart G)(P0:0<p)
    (L:ℕ)(K:totalCap g<(L:ℝ))(S:sin (p/2)≠0)(T:sin (-p/2)≠0):
    pairedPlus g p L S T/pairedMinus g p L S T=
      (L:ℝ)/((L:ℝ)-deriv (scatteringAngle g) p) ∧
    0<pairedPlus g p L S T/pairedMinus g p L S T:=by
  obtain ⟨E,F⟩:=actual_rapidity_paired_blocks H P P0 L K S T
  have U:=uSlope_negative g p S
  have R:= (positive_reduced_gaudin H P L K).2
  have N:0<(L:ℝ):=by have C:=totalCap_nonneg g;linarith
  rw [E,F]
  have J:((L:ℝ)/uSlope g p)/(((L:ℝ)-deriv (scatteringAngle g) p)/uSlope g p)=
      (L:ℝ)/((L:ℝ)-deriv (scatteringAngle g) p):=by
    field_simp [U.ne,R.ne']
  rw [J]
  exact ⟨rfl,div_pos N R⟩

#print axioms derivative_pair_parity
#print axioms actual_rapidity_paired_blocks
#print axioms actual_paired_positive_ratio
end AdS5CFT4.Perturbative.BetheFiniteG
