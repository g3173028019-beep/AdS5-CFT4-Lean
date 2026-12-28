import AdS5CFT4.Perturbative.BMNPhaseOrthogonality
import AdS5CFT4.Perturbative.BMNSplitProtected
/-! # Closed finite nonplanar daughter coefficients, with resonances regular.
The raw exact coefficient reduces to four geometric polynomials. A
finite-length coincident daughter/parent momentum must not be discarded
by dividing a geometric polynomial by its vanishing denominator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open Finset Module TwoLoop
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def rawSplit (J k:ℕ) (z p:ℂ):ℂ:=
    ∑ r∈range (J+1),if k<r then phase z r*
      (phase p (r-k:ℕ)-phase p (r-1-k:ℕ)) else 0
def G (L:ℕ) (x:ℂ):ℂ:=∑ a∈range L,x^a
theorem G_read (L:ℕ) (x:ℂ):G L x=if x=1 then (L:ℂ) else (x^L-1)/(x-1):=by
  unfold G
  split <;>rename_i E
  · simp [E]
  · apply (eq_div_iff (sub_ne_zero.mpr E)).mpr
    exact geom_sum_mul x L
theorem raw_shift (J k:ℕ) (z p:ℂ):rawSplit J k z p=
    ∑ a∈range (J-k),phase z (k+1+a:ℕ)*(phase p (a+1:ℕ)-phase p a):=by
  unfold rawSplit
  rw [sum_above_cut]
  apply sum_congr rfl
  intro a A
  rw [show k+1+a-k=a+1 by omega,show k+1+a-1-k=a by omega]
theorem parent_phase_shift {z:ℂ} (Z:z≠0) (k a:ℕ):
    phase z (k+1+a:ℕ)=z^(k+1)*z^a+(z⁻¹)^(k+2)*(z⁻¹)^a:=by
  change modeF z (k+1+a)=_
  rw [phase_pow Z,pow_add,pow_add,show k+2=k+1+1 by omega,pow_succ]
  ring
theorem daughter_phase_diff {p:ℂ} (P:p≠0) (a:ℕ):
    phase p (a+1:ℕ)-phase p a=(p-1)*p^a+(p⁻¹-1)*p⁻¹*(p⁻¹)^a:=by
  change modeF p (a+1)-modeF p a=_
  rw [phase_pow P,phase_pow P,pow_succ,pow_succ]
  ring
theorem actual_geometric (J k:ℕ) {z p:ℂ} (Z:z≠0) (P:p≠0):
    rawSplit J k z p=
    z^(k+1)*(p-1)*G (J-k) (z*p)+
    (z⁻¹)^(k+2)*(p-1)*G (J-k) (z⁻¹*p)+
    z^(k+1)*(p⁻¹-1)*p⁻¹*G (J-k) (z*p⁻¹)+
    (z⁻¹)^(k+2)*(p⁻¹-1)*p⁻¹*G (J-k) (z⁻¹*p⁻¹):=by
  rw [raw_shift]
  unfold G
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [parent_phase_shift Z,daughter_phase_diff P]
  simp only [mul_pow]
  ring
theorem raw_zero_daughter (J k:ℕ) (z:ℂ):rawSplit J k z 1=0:=by simp [rawSplit,phase]
theorem geometric_daughter_coefficient (c:ThreeColors ι) (J k:ℕ) {z:ℂ} (Z:z≠0) (m:Gap (J-k)):
    let p:=momentum (J-k) m
    (completeEigenbasis c (J-k)).repr (daughterVector J k z) m=
    (z^(k+1)*(p-1)*G (J-k) (z*p)+
    (z⁻¹)^(k+2)*(p-1)*G (J-k) (z⁻¹*p)+
    z^(k+1)*(p⁻¹-1)*p⁻¹*G (J-k) (z*p⁻¹)+
    (z⁻¹)^(k+2)*(p⁻¹-1)*p⁻¹*G (J-k) (z⁻¹*p⁻¹))/daughterNorm (J-k) m:=by
  dsimp only
  rw [actual_daughter_coefficient]
  change rawSplit J k z (momentum (J-k) m)/_=_
  rw [actual_geometric J k (p:=momentum (J-k) m) Z (Complex.exp_ne_zero _)]
end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.geometric_daughter_coefficient
