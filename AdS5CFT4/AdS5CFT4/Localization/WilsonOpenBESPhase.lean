import AdS5CFT4.Localization.WilsonOpenBESBound
import AdS5CFT4.Perturbative.SL2FiniteGExteriorRapidity
/-! Full real physical opposite-momentum BES phase with a finite
global Lipschitz constant at each finite g, including p=0,π.
The two-index summable bound follows from the actual Bessel
coefficient and charge decay, not a regularity assumption. -/
noncomputable section
open Real Complex Set Filter
namespace AdS5CFT4.Localization.WilsonOpen
open Perturbative.BES Perturbative.MagnonRep

def weight(g:ℝ)(n:ℕ):ℝ:=((n:ℝ)+1)*rad g^n
def bulkMajor(g:ℝ)(k:ℕ×ℕ):ℝ:=64*g^2*(2*ampCap g+1)*zeta 2*weight g k.1*weight g k.2
def bulkCap(g:ℝ):ℝ:=∑'k,bulkMajor g k

lemma bulkMajor_nonneg(g:ℝ)(k:ℕ×ℕ):0≤bulkMajor g k:=by
  unfold bulkMajor weight;positivity [rad_pos g,ampCap_nonneg g,(zetaPos (s:=2) (by decide)).le]
lemma bulkCap_nonneg(g:ℝ):0≤bulkCap g:=tsum_nonneg (bulkMajor_nonneg g)
lemma bulkMajor_summable(g:ℝ):Summable (bulkMajor g):=by
  have R:‖rad g‖<1:=by rw [Real.norm_eq_abs,abs_of_pos (rad_pos g)];exact rad_lt g
  have A:=summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 R
  have B:=summable_geometric_of_lt_one (rad_pos g).le (rad_lt g)
  have S:Summable (weight g):=by unfold weight;simpa only [pow_one,add_mul,one_mul] using A.add B
  have T:=S.mul_of_nonneg S (fun n=>by unfold weight;positivity [rad_pos g]) (fun n=>by unfold weight;positivity [rad_pos g])
  convert T.mul_left (64*g^2*(2*ampCap g+1)*zeta 2) using 1
  ext k;unfold bulkMajor;ring

lemma mixed_diff(g p q x y:ℝ)(D:|q-y|=|p-x|)(n m:ℕ):
    |chargeReal g p n*chargeReal g q m-chargeReal g x n*chargeReal g y m|≤
      4*(2*ampCap g+1)*rad g^n*rad g^m*|p-x|:=by
  let a:=chargeReal g p n
  let b:=chargeReal g q m
  let c:=chargeReal g x n
  let d:=chargeReal g y m
  change |a*b-c*d|≤_
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have U:|a-c|≤(2*ampCap g+1)*rad g^n*|p-x|:=charge_rad_diff _ _ _ _
  have V:|b-d|≤(2*ampCap g+1)*rad g^m*|p-x|:=by rw [←D];exact charge_rad_diff _ _ _ _
  have B:|b|≤2*rad g^m:=charge_rad_bound _ _ _
  have C:|c|≤2*rad g^n:=charge_rad_bound _ _ _
  exact (add_le_add (mul_le_mul U B (abs_nonneg _) (by positivity [ampCap_nonneg g,rad_pos g]))
    (mul_le_mul C V (abs_nonneg _) (by positivity [rad_pos g]))).trans_eq (by ring)

lemma bulkTerm_diff(g p x:ℝ)(k:ℕ×ℕ):
    |allTerm g p (-p) k-allTerm g x (-x) k|≤bulkMajor g k*|p-x|:=by
  have E:|-p-(-x)|=|p-x|:=by rw [show -p-(-x)= -(p-x) by ring,abs_neg]
  rcases k with ⟨n,m⟩
  unfold allTerm
  split
  · rw [←mul_sub,abs_mul]
    unfold chargeWedge
    rw [sub_sub_sub_comm]
    have U:=mixed_diff g p (-p) x (-x) E n m
    have V:=mixed_diff g (-p) p (-x) x E.symm n m
    rw [E] at V
    refine (mul_le_mul (allCoefficient_bound g n m) ((abs_sub _ _).trans (add_le_add U V))
      (abs_nonneg _) (by positivity [(zetaPos (s:=2) (by decide)).le])).trans_eq ?_
    unfold bulkMajor weight
    ring
  · simp only [sub_self,abs_zero]
    exact mul_nonneg (bulkMajor_nonneg _ _) (abs_nonneg _)

theorem actual_bulk_lip(g p q:ℝ):
    |theta g p (-p)-theta g q (-q)|≤bulkCap g*|p-q|:=by
  unfold theta bulkCap
  rw [←Summable.tsum_sub (allPhase_summable _ _ _) (allPhase_summable _ _ _),←tsum_mul_right]
  have Q(k:ℕ×ℕ):‖allTerm g p (-p) k-allTerm g q (-q) k‖≤bulkMajor g k*|p-q|:=by rw [Real.norm_eq_abs];exact bulkTerm_diff _ _ _ _
  have S:Summable (fun k=>‖allTerm g p (-p) k-allTerm g q (-q) k‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) Q ((bulkMajor_summable g).mul_right _)
  rw [←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum Q ((bulkMajor_summable g).mul_right _))

lemma charge_pi_equal(g:ℝ)(n:ℕ):chargeReal g (-π) n=chargeReal g π n:=by
  unfold chargeReal
  rw [Perturbative.BetheFiniteG.amp_odd,neg_pow]
  have E:((n:ℝ)+1)*(-π/2)= -(((n:ℝ)+1)*(π/2)):=by ring
  rw [E,Real.sin_neg]
  rcases Nat.even_or_odd n with H|H
  · have J:Odd (n+1):=H.add_odd odd_one
    rw [J.neg_one_pow]
    ring
  · have J:Even (n+1):=H.add_odd odd_one
    obtain ⟨k,K⟩:=J
    have U:((n:ℝ)+1)*(π/2)=(k:ℝ)*π:=by
      have Z:((n:ℝ)+1)=(k:ℝ)+(k:ℝ):=by exact_mod_cast K
      rw [Z];ring
    rw [U,Real.sin_nat_mul_pi]
    ring

theorem bulk_pi(g:ℝ):theta g π (-π)=0:=by
  unfold theta
  have E(k:ℕ×ℕ):allTerm g π (-π) k=0:=by
    unfold allTerm chargeWedge
    rw [charge_pi_equal,charge_pi_equal,sub_self,mul_zero]
    split <;>rfl
  simp_rw [E,tsum_zero]

#print axioms actual_bulk_lip
#print axioms bulk_pi
end AdS5CFT4.Localization.WilsonOpen
