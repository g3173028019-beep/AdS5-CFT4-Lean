import AdS5CFT4.Perturbative.BESCouplingChargeJet

/-! Actual full charge-index coupling jet of the opposite-momentum
physical BES phase. Each derivative contains the differentiated
thermal coefficient and the differentiated literal charge wedge;
both are bounded uniformly on the genuine compact small-p chart. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MagnonRep BetheFiniteG
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def wedgeG(g p q:ℝ)(n m:ℕ):ℝ:=
    (chargeG g p n*chargeReal g q m+chargeReal g p n*chargeG g q m)-
    (chargeG g q n*chargeReal g p m+chargeReal g q n*chargeG g p m)

theorem wedgeG_jet(g p q:ℝ)(n m:ℕ):HasDerivAt (fun a=>chargeWedge a p q n m)
    (wedgeG g p q n m) g:=by
  unfold chargeWedge wedgeG
  convert ((actual_chargeG_jet g p n).mul (actual_chargeG_jet g q m)).sub
    ((actual_chargeG_jet g q n).mul (actual_chargeG_jet g p m)) using 1

def termG(g p q:ℝ)(k:ℕ×ℕ):ℝ:=if k.1<k.2 then
    coefficientGJet g k.1 k.2*chargeWedge g p q k.1 k.2+
      allCoefficient g k.1 k.2*wedgeG g p q k.1 k.2 else 0

theorem termG_jet(g p q:ℝ)(k:ℕ×ℕ):
    HasDerivAt (fun a=>allTerm a p q k) (termG g p q k) g:=by
  by_cases H:k.1<k.2
  · simp only [allTerm,termG,H,if_true]
    exact (actual_coefficientG_jet g k.1 k.2).mul (wedgeG_jet g p q k.1 k.2)
  · simp [allTerm,termG,H];exact hasDerivAt_const g 0

theorem wedge_half(g p q:ℝ)(n m:ℕ)(P:|amplitude g p|≤1/2)(Q:|amplitude g q|≤1/2):
    |chargeWedge g p q n m|≤2*(1/2:ℝ)^n*(1/2:ℝ)^m:=by
  unfold chargeWedge
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have A:=mul_le_mul (charge_half_bound P n) (charge_half_bound Q m) (abs_nonneg _) (by positivity)
  have B:=mul_le_mul (charge_half_bound Q n) (charge_half_bound P m) (abs_nonneg _) (by positivity)
  exact (add_le_add A B).trans_eq (by ring)

theorem wedgeG_half(g p q:ℝ)(n m:ℕ)(P:|amplitude g p|≤1/2)(Q:|amplitude g q|≤1/2):
    |wedgeG g p q n m|≤16*(1/2:ℝ)^n*(1/2:ℝ)^m:=by
  unfold wedgeG
  refine (abs_sub _ _).trans ?_
  apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
  simp only [abs_mul]
  have A:=mul_le_mul (chargeG_half_bound g p n P) (charge_half_bound Q m) (abs_nonneg _) (by positivity)
  have B:=mul_le_mul (charge_half_bound P n) (chargeG_half_bound g q m Q) (abs_nonneg _) (by positivity)
  have C:=mul_le_mul (chargeG_half_bound g q n Q) (charge_half_bound P m) (abs_nonneg _) (by positivity)
  have D:=mul_le_mul (charge_half_bound Q n) (chargeG_half_bound g p m P) (abs_nonneg _) (by positivity)
  exact (add_le_add (add_le_add A B) (add_le_add C D)).trans_eq (by ring)

def gPairMajor(G:ℝ)(k:ℕ×ℕ):ℝ:=
    (32*G+128*G^2)*zeta 2*pairWeight k.1*pairWeight k.2

theorem gPairMajor_summable(G:ℝ):Summable (gPairMajor G):=by
  have A:=summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=1/2) (by norm_num)
  have B:=summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)
  have S:Summable pairWeight:=by unfold pairWeight;simpa only [pow_one,add_mul,one_mul] using A.add B
  have T:=S.mul_of_nonneg S (fun n=>by unfold pairWeight;positivity) (fun n=>by unfold pairWeight;positivity)
  convert T.mul_left ((32*G+128*G^2)*zeta 2) using 1
  ext k;unfold gPairMajor;ring

theorem actual_termG_bound {g G p:ℝ}(H:|g|≤G)(P:|p|≤radius G)(k:ℕ×ℕ):
    ‖termG g p (-p) k‖≤gPairMajor G k:=by
  have A:=amp_small_chart H P
  have B:=amp_small_chart H (show |-p|≤radius G by rwa [abs_neg])
  have Z:0≤zeta 2:=(zetaPos (by decide:1<2)).le
  have G0:0≤G:=(abs_nonneg g).trans H
  have Q:g^2≤G^2:=by rw [←sq_abs g];exact pow_le_pow_left₀ (abs_nonneg _) H 2
  rw [Real.norm_eq_abs]
  unfold termG
  split
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have C:|coefficientGJet g k.1 k.2|≤16*G*((k.1:ℝ)+1)*((k.2:ℝ)+1)*zeta 2:=
      (coefficientG_bound _ _ _).trans (by gcongr)
    have D:|allCoefficient g k.1 k.2|≤8*G^2*((k.1:ℝ)+1)*((k.2:ℝ)+1)*zeta 2:=
      (allCoefficient_bound _ _ _).trans (by gcongr)
    have U:=mul_le_mul C (wedge_half g p (-p) k.1 k.2 A B) (abs_nonneg _) (by positivity)
    have V:=mul_le_mul D (wedgeG_half g p (-p) k.1 k.2 A B) (abs_nonneg _) (by positivity)
    exact (add_le_add U V).trans_eq (by unfold gPairMajor pairWeight;ring)
  · rw [abs_zero]
    unfold gPairMajor pairWeight
    positivity

theorem actual_phaseG_derivative {g G p:ℝ}(H:|g|<G)(P:|p|≤radius G):
    HasDerivAt (fun a=>theta a p (-p)) (∑'k:ℕ×ℕ,termG g p (-p) k) g:=by
  have E:g∈Ioo (-G) G:=abs_lt.mp H
  unfold theta
  exact hasDerivAt_tsum_of_isPreconnected (gPairMajor_summable G) isOpen_Ioo isPreconnected_Ioo
    (fun k y _=>termG_jet y p (-p) k)
    (fun k y Y=>actual_termG_bound (abs_le.mpr ⟨Y.1.le,Y.2.le⟩) P k)
    E (allPhase_summable g p (-p)) E

#print axioms actual_termG_bound
#print axioms actual_phaseG_derivative
end AdS5CFT4.Perturbative.BES
