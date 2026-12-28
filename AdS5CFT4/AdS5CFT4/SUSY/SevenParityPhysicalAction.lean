import AdS5CFT4.SUSY.SevenParityPhysicalProbe
import AdS5CFT4.Perturbative.SevenNonplanar

/-! # Full actual three-operator block and planar local odd charge

Use the previously checked independent odd/single-even columns and
our new actual double-trace column. The marked planar local charge
is sum [P_{j+1},P_j] in the cyclic word; its two permutations of
three neighboring letters are computed literally, not inferred
from a parity degeneracy. The first-level odd image is exactly E.
-/
noncomputable section
namespace AdS5CFT4.SUSY.SevenParity
open AdS5CFT4.Perturbative Matrix TraceCut MvPolynomial
open ThreeMagnon
open scoped BigOperators

variable {ι:Type*}[Fintype ι][DecidableEq ι]
lemma canon_same (u v:Word)(h:canon u=canon v):
    (obs u:Pol ι ℂ)=obs v := by
  rw [←best_obs u.length u,←best_obs v.length v]
  exact congrArg obs h

lemma old_even : (sevenEven three:Pol ι ℂ)=even := by
  unfold sevenEven three even
  rw [canon_same (word3 4 0 0) a7 (by decide),
    canon_same (word3 3 1 0) b7 (by decide),
    canon_same (word3 3 0 1) c7 (by decide),
    canon_same (word3 2 2 0) d7 (by decide),
    canon_same (word3 2 1 1) e7 (by decide)]
lemma old_odd : (sevenOdd three:Pol ι ℂ)=odd := by
  unfold sevenOdd three odd
  rw [canon_same (word3 3 1 0) b7 (by decide),
    canon_same (word3 3 0 1) c7 (by decide)]
lemma old_double : (ThreeMagnon.Seven.residual:Pol ι ℂ)=10*double := by
  unfold ThreeMagnon.Seven.residual double
  rw [canon_same ThreeMagnon.Seven.XXXZZ wA (by decide),
    canon_same ThreeMagnon.Seven.XXZXZ wB (by decide),
    canon_same ThreeMagnon.Seven.XXZZZ wC (by decide),
    canon_same ThreeMagnon.Seven.XZXZZ wF (by decide),
    canon_same ThreeMagnon.Seven.ZZ wZZ (by decide),
    canon_same ThreeMagnon.Seven.XZ wXZ (by decide)]

def matrixH (N:ℂ):Matrix (Fin 3) (Fin 3) ℂ :=
  !![5*N,0,0;0,5*N,4;0,10,4*N]

theorem actual_raw_H {T:Type*}[CommRing T][Algebra ℂ T]
    (φ:Pol ι ℂ→+*T)(h:∀ f,φ (obs [f])=0):
    (φ (oneLoop odd)=5*(Fintype.card ι:T)*φ odd) ∧
    (φ (oneLoop even)=5*(Fintype.card ι:T)*φ even+10*φ double) ∧
    (φ (oneLoop double)=4*φ even+4*(Fintype.card ι:T)*φ double) := by
  have X := ThreeMagnon.Seven.full_action φ h
  rw [old_even,old_odd,old_double,map_mul,map_ofNat] at X
  exact ⟨X.1,X.2,actual_even_double φ h⟩

lemma physical_H (N:ℕ)(hN:0<N)(v:Fin 3→ℂ) :
    SixImpurity.suEval N (oneLoop (rawState v)) = state N (matrixH (N:ℂ)*ᵥ v) := by
  obtain ⟨O,E,V⟩:=actual_raw_H (SixImpurity.suEval N) (SixImpurity.su_singleton N hN)
  have H0 : (matrixH (N:ℂ)*ᵥ v) 0=5*(N:ℂ)*v 0 := by
    simp [matrixH,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  have H1 : (matrixH (N:ℂ)*ᵥ v) 1=5*(N:ℂ)*v 1+4*v 2 := by
    simp [matrixH,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  have H2 : (matrixH (N:ℂ)*ᵥ v) 2=10*v 1+4*(N:ℂ)*v 2 := by
    simp [matrixH,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  unfold state rawState
  simp only [oneLoop_add,BMN.loop_scale,map_add,map_mul,SixImpurity.suEval_C,O,E,V,
    Fintype.card_fin,H0,H1,H2,map_natCast,map_ofNat]
  ring

def prefixPlus : Word→Word
  | a::b::c::l=>b::c::a::l
  | w=>w
def prefixMinus : Word→Word
  | a::b::c::l=>c::a::b::l
  | w=>w

def rotations (w:Word):List Word :=
  (List.range w.length).map fun i=> (rot^[i]) w

def chargePos (w:Word):List Word := (rotations w).map prefixPlus
def chargeNeg (w:Word):List Word := (rotations w).map prefixMinus

def planarChargeWord (w:Word):Pol ι ℂ :=
  ((chargePos w).map obs).sum-((chargeNeg w).map obs).sum

theorem charge_certificate :
    ((chargePos b7++chargeNeg c7++List.replicate 3 b7++List.replicate 3 c7).map canon).Perm
      ((chargeNeg b7++chargePos c7++List.replicate 2 a7++List.replicate 2 d7++List.replicate 2 e7).map canon) := by decide

theorem actual_planar_odd_image :
    (planarChargeWord b7-planarChargeWord c7:Pol ι ℂ)=even := by
  have H:=(charge_certificate.map (obs:Word→Pol ι ℂ)).sum_eq
  rw [canonical_sum,canonical_sum] at H
  simp only [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,nsmul_eq_mul] at H
  unfold planarChargeWord even
  linear_combination H

lemma transpose_read (X Z:Matrix ι ι ℂ)(w:Word) :
    readAt X.transpose Z.transpose (obs w) = readAt X Z (obs w.reverse) := by
  rw [obs_at,obs_at]
  have V (w:Word) : valueWord X.transpose Z.transpose w=(valueWord X Z w.reverse).transpose := by
    induction w with
    | nil=>simp [valueWord]
    | cons f w ih=>
      rw [List.reverse_cons,BMN.value_append,Matrix.transpose_mul]
      cases f <;>simp [valueWord,ih]
  rw [V,Matrix.trace_transpose]

lemma reversal_even (X Z:Matrix ι ι ℂ) :
    readAt X.transpose Z.transpose (even:Pol ι ℂ)=readAt X Z even := by
  simp only [even,map_add,map_sub,map_mul,map_ofNat,transpose_read]
  rw [canon_same a7.reverse a7 (by decide),
    canon_same b7.reverse c7 (by decide),canon_same c7.reverse b7 (by decide),
    canon_same d7.reverse d7 (by decide),canon_same e7.reverse e7 (by decide)]
  ring
lemma reversal_odd (X Z:Matrix ι ι ℂ) :
    readAt X.transpose Z.transpose (odd:Pol ι ℂ)= -readAt X Z odd := by
  simp only [odd,map_sub,transpose_read]
  rw [canon_same b7.reverse c7 (by decide),canon_same c7.reverse b7 (by decide)]
  ring
lemma reversal_double (X Z:Matrix ι ι ℂ) :
    readAt X.transpose Z.transpose (double:Pol ι ℂ)=readAt X Z double := by
  simp only [double,map_add,map_sub,map_mul,transpose_read]
  rw [canon_same wA.reverse wA (by decide),canon_same wB.reverse wB (by decide),
    canon_same wC.reverse wC (by decide),canon_same wF.reverse wF (by decide),
    canon_same wZZ.reverse wZZ (by decide),canon_same wXZ.reverse wXZ (by decide)]

#print axioms physical_H
#print axioms actual_planar_odd_image
#print axioms reversal_odd
#print axioms reversal_even
#print axioms reversal_double
end AdS5CFT4.SUSY.SevenParity
