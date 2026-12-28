import AdS5CFT4.Perturbative.BETHEFiniteGChargeLipschitz
import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform Lipschitz bound for the actual all-charge BES phase on
opposite physical momenta. The absolute sum is controlled by an explicit
summable two-index polynomial-geometric majorant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real
set_option backward.isDefEq.respectTransparency false

theorem amp_small_chart {g G p:ℝ}(H:|g|≤G)(P:|p|≤BetheFiniteG.radius G):
    |amplitude g p|≤1/2:=by
  have G0:0≤G:=(abs_nonneg g).trans H
  have D:0<2*(G+1):=by positivity
  calc
    _≤|g| * |p|:=actual_amplitude_small g p
    _≤G*BetheFiniteG.radius G:=mul_le_mul H P (abs_nonneg _) G0
    _≤_:=by unfold BetheFiniteG.radius;rw [mul_one_div,div_le_iff₀ D];linarith

theorem charge_half_bound {g p:ℝ}(P:|amplitude g p|≤1/2)(n:ℕ):
    |chargeReal g p n|≤(1/2:ℝ)^n:=by
  have B:=all_charge_decay g p n (1/2) P
  rw [pow_succ,show 2*((1/2:ℝ)^n*(1/2))=(1/2:ℝ)^n by ring] at B
  exact B.trans (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg n)))

theorem mixed_charge_diff {g p q x y:ℝ}
    (P:|amplitude g p|≤1/2)(Q:|amplitude g q|≤1/2)
    (X:|amplitude g x|≤1/2)(Y:|amplitude g y|≤1/2)
    (D:|q-y|=|p-x|)(n m:ℕ):
    |chargeReal g p n*chargeReal g q m-chargeReal g x n*chargeReal g y m|≤
      2*(2*ampCap g+1)*(1/2:ℝ)^n*(1/2:ℝ)^m*|p-x|:=by
  have C0:0≤2*ampCap g+1:=by unfold ampCap;positivity
  let a:=chargeReal g p n
  let b:=chargeReal g q m
  let c:=chargeReal g x n
  let d:=chargeReal g y m
  change |a*b-c*d|≤_
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have U:|a-c|≤(2*ampCap g+1)*(1/2:ℝ)^n*|p-x|:=charge_diff P X n
  have V:|b-d|≤(2*ampCap g+1)*(1/2:ℝ)^m*|p-x|:=by rw [←D];exact charge_diff Q Y m
  have B:|b|≤(1/2:ℝ)^m:=charge_half_bound Q m
  have C:|c|≤(1/2:ℝ)^n:=charge_half_bound X n
  exact (add_le_add (mul_le_mul U B (abs_nonneg _) (by positivity))
    (mul_le_mul C V (abs_nonneg _) (by positivity))).trans_eq (by ring)

def pairWeight(n:ℕ):ℝ:=((n:ℝ)+1)*(1/2:ℝ)^n

def pairMajor(g:ℝ)(k:ℕ×ℕ):ℝ:=
  32*g^2*(2*ampCap g+1)*zeta 2*pairWeight k.1*pairWeight k.2

theorem pairMajor_summable(g:ℝ):Summable (pairMajor g):=by
  have A:=summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=1/2) (by norm_num)
  have B:=summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)
  have S:Summable pairWeight:=by unfold pairWeight;simpa only [pow_one,add_mul,one_mul] using A.add B
  have T:=S.mul_of_nonneg S (fun n=>by unfold pairWeight;positivity)
    (fun n=>by unfold pairWeight;positivity)
  convert T.mul_left (32*g^2*(2*ampCap g+1)*zeta 2) using 1
  ext k;unfold pairMajor;ring

theorem pairMajor_nonneg(g:ℝ)(k:ℕ×ℕ):0≤pairMajor g k:=by
  unfold pairMajor ampCap pairWeight
  positivity [(zetaPos (s:=2) (by decide)).le]

theorem pairTerm_diff {g G p x:ℝ}(H:|g|≤G)
    (P:|p|≤BetheFiniteG.radius G)(X:|x|≤BetheFiniteG.radius G)(k:ℕ×ℕ):
    |allTerm g p (-p) k-allTerm g x (-x) k|≤pairMajor g k*|p-x|:=by
  have A:=amp_small_chart H P
  have B:=amp_small_chart H (show |-p|≤BetheFiniteG.radius G by rwa [abs_neg])
  have C:=amp_small_chart H X
  have D:=amp_small_chart H (show |-x|≤BetheFiniteG.radius G by rwa [abs_neg])
  have Z:0≤zeta 2:=(zetaPos (s:=2) (by decide)).le
  have E:|-p-(-x)|=|p-x|:=by rw [show -p-(-x)= -(p-x) by ring,abs_neg]
  rcases k with ⟨n,m⟩
  unfold allTerm
  split
  · rename_i F
    simp only [F,if_true]
    rw [←mul_sub,abs_mul]
    unfold chargeWedge
    rw [sub_sub_sub_comm]
    have U:=mixed_charge_diff A B C D E n m
    have V:=mixed_charge_diff B A D C E.symm n m
    rw [E] at V
    have W:|chargeReal g p n*chargeReal g (-p) m-chargeReal g x n*chargeReal g (-x) m-
        (chargeReal g (-p) n*chargeReal g p m-chargeReal g (-x) n*chargeReal g x m)|≤_ :=
      (abs_sub _ _).trans (add_le_add U V)
    refine (mul_le_mul (allCoefficient_bound g n m) W (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold pairMajor pairWeight
    ring
  · rename_i F
    simp only [F,if_false,sub_self,abs_zero]
    exact mul_nonneg (pairMajor_nonneg _ _) (abs_nonneg _)

def pairCap(g:ℝ):ℝ:=∑' k,pairMajor g k

theorem actual_pair_lipschitz {g G p x:ℝ}(H:|g|≤G)
    (P:|p|≤BetheFiniteG.radius G)(X:|x|≤BetheFiniteG.radius G):
    |theta g p (-p)-theta g x (-x)|≤pairCap g*|p-x|:=by
  unfold theta pairCap
  rw [←Summable.tsum_sub (allPhase_summable _ _ _) (allPhase_summable _ _ _),←tsum_mul_right]
  have Q(k:ℕ×ℕ):‖allTerm g p (-p) k-allTerm g x (-x) k‖≤pairMajor g k*|p-x|:=by
    rw [Real.norm_eq_abs];exact pairTerm_diff H P X k
  have S:Summable (fun k=>‖allTerm g p (-p) k-allTerm g x (-x) k‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) Q ((pairMajor_summable g).mul_right _)
  rw [←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum Q ((pairMajor_summable g).mul_right _))
#print axioms actual_pair_lipschitz
end AdS5CFT4.Perturbative.BES
