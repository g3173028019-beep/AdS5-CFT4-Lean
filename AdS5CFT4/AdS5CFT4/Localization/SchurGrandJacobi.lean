import AdS5CFT4.Localization.SchurGrandCanonical
import AdS5CFT4.Localization.SchurGrandDeterminant
/-! The remaining mathematical input is now only the Jacobi
theta product of the literal paired one-body factors (BDF
Eq.12), weighted by the even/odd Fourier mode. The actual
gas determinant and physical parity normalization are
independently derived, not put into the input Eq.14. -/
noncomputable section
open Real Filter Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.SchurGrand
open SchurGas

def pairedFactor(r κ:ℝ)(n:ℕ):ℝ:=((1+r^(2*(2*n+1))+κ*r^(2*n+1))/(1+r^(2*(2*n+1))))^2
def pairedProduct(r κ:ℝ):ℝ:=∏'n:ℕ,pairedFactor r κ n

theorem actual_pair_product{r:ℝ}(R:0<r)(R1:r<1)(κ:ℝ):
    pairedProduct r κ=grandGas r κ:=by
  let F(p:ℤ):ℝ:=1+κ*lambda r p
  let E:ℤ≃ℤ:=Equiv.addRight 1
  have H:HasProd (F∘E) (grandGas r κ):=(E.hasProd_iff).mpr (actual_fredholm R R1 κ)
  have A:=H.nat_mul_neg_add_one
  have T (n:ℕ) : (F∘E) (n:ℤ) * (F∘E) (-((n:ℤ)+1))=pairedFactor r κ n:=by
    change (1+κ*lambda r ((n:ℤ)+1))*(1+κ*lambda r (-((n:ℤ)+1)+1))=_
    rw [show -((n:ℤ)+1)+1=-(n:ℤ) by ring]
    unfold lambda pairedFactor
    rw [←Int.natCast_succ,level_nat_succ,level_neg_nat]
    field_simp [show 0<(1+r^(2*(2*n+1))) from by positivity]
    <;>ring
  simp_rw [T] at A
  exact A.tprod_eq

theorem mode_parity(l j:ℕ)(H:l%2≠j%2):(modePoly l).coeff j=0:=by
  by_cases D:l<j
  · exact mode_excess l j D
  · have J:j≤l:=by omega
    let k:ℕ:=(l-j)/2
    have E:l=j+2*k+1:=by unfold k;omega
    rw [E,modePoly,P_odd]

theorem parity_weight(r u κ:ℝ)(l j:ℕ):
    parityDelta r l*term u κ (l,j)=parityDelta r j*term u κ (l,j):=by
  by_cases H:l%2=j%2
  · simp [parityDelta,H]
  · simp [term,mode_parity l j H]

lemma parity_bound{r:ℝ}(R:0<r)(R1:r<1)(n:ℕ):
    |parityDelta r n| ≤ max 1 (oddDelta r):=by
  rw [abs_of_pos (parity_pos R R1 n)]
  unfold parityDelta
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

def weightedTheta(u κ:ℝ):ℝ:=
    ∑'l:ℕ,parityDelta (u^2) l*(u^(l^2)*(modePoly l).eval κ)

theorem weighted_series{u κ:ℝ}(U:0<u)(U1:u<1)(K:|κ|≤1):
    weightedTheta u κ=∑'j,parityDelta (u^2) j*thetaCoeff u j*κ^j:=by
  let r:=u^2
  have R:0<r:=pow_pos U _
  have R1:r<1:=pow_lt_one₀ U.le U1 (by decide)
  let f(z:ℕ×ℕ):ℝ:=parityDelta r z.1*term u κ z
  have F:Summable f:=Summable.of_norm (by
    apply ((absolute_table U U1 K).mul_left (max 1 (oddDelta r))).of_nonneg_of_le
      (fun z=>norm_nonneg (f z))
    intro z
    unfold f
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (parity_bound R R1 z.1) (abs_nonneg _))
  have row(l:ℕ):(∑'j:ℕ,term u κ (l,j))=u^(l^2)*(modePoly l).eval κ:=by
    unfold term
    simp only
    simp_rw [mul_assoc]
    rw [tsum_mul_left]
    have E:(∑'j:ℕ,(modePoly l).coeff j*κ^j)= (modePoly l).eval κ:=by
      rw [tsum_eq_sum (s:=(modePoly l).support) (fun j J=>by rw [notMem_support_iff.mp J,zero_mul]),eval_eq_sum]
      rfl
    rw [E]
  change (∑'l:ℕ,parityDelta r l*(u^(l^2)*(modePoly l).eval κ))=_
  simp_rw [←row,←tsum_mul_left]
  change (∑'l:ℕ,∑'j:ℕ,f (l,j))=_
  rw [←F.tsum_prod]
  let E:ℕ×ℕ≃ℕ×ℕ:=Equiv.prodComm ℕ ℕ
  rw [←E.tsum_eq f]
  change (∑'z:ℕ×ℕ,(f∘E) z)=_
  rw [(F.comp_injective E.injective).tsum_prod]
  simp only [Function.comp_apply,E,Equiv.prodComm_apply,Prod.swap,Prod.fst,Prod.snd,f]
  simp_rw [parity_weight r u κ,tsum_mul_left,term,tsum_mul_right]
  simp [thetaCoeff,r,mul_assoc]

theorem weighted_abs{u:ℝ}(U:0<u)(U1:u<1):
    Summable (fun n=>|parityDelta (u^2) n*thetaCoeff u n|):=by
  have R:0<u^2:=pow_pos U _
  have R1:u^2<1:=pow_lt_one₀ U.le U1 (by decide)
  apply ((coeff_sum_abs U U1).mul_left (max 1 (oddDelta (u^2)))).of_nonneg_of_le (fun _=>abs_nonneg _)
  intro n
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (parity_bound R R1 n) (abs_nonneg _)

theorem raw_coeff_abs{r:ℝ}(R:0<r)(R1:r<1):
    Summable (fun n=>|theta4R (r^2)*spectralCanonical n r|):=by
  apply ((Real.summable_pow_div_factorial (total r)).mul_left (|theta4R (r^2)|)).of_nonneg_of_le
    (fun _=>abs_nonneg _)
  intro n
  rw [abs_mul,abs_of_pos (canonical_positive n R R1)]
  exact mul_le_mul_of_nonneg_left (spec_bound R R1 n) (abs_nonneg _)

/-- From the literal paired Jacobi product alone, derive the
physical normalized grand identity (the former Eq.14 input). -/
theorem grand_from_Jacobi{u:ℝ}(U:0<u)(U1:u<1)
    (Jacobi:∀κ:ℝ,|κ|≤1→theta4R (u^4)*pairedProduct (u^2) κ=weightedTheta u κ):
    ∀κ:ℝ,|κ|≤1→thetaGrand u κ=∑'n,grandCoeff (u^2) n*κ^n:=by
  have R:0<u^2:=pow_pos U _
  have R1:u^2<1:=pow_lt_one₀ U.le U1 (by decide)
  have H:∀κ:ℝ,|κ|≤1→(∑'n,(parityDelta (u^2) n*thetaCoeff u n)*κ^n)=
      ∑'n,(theta4R ((u^2)^2)*spectralCanonical n (u^2))*κ^n:=by
    intro κ K
    rw [←weighted_series U U1 K,←Jacobi κ K,actual_pair_product R R1]
    unfold grandGas
    simp_rw [mul_assoc]
    rw [tsum_mul_left,show (u^2)^2=u^4 by ring]
  have E:=scalar_unique (weighted_abs U U1) (raw_coeff_abs R R1) H
  have Q(n:ℕ):thetaCoeff u n=grandCoeff (u^2) n:=by
    have A:=congrFun E n
    unfold grandCoeff
    rw [←mul_div_assoc]
    apply (eq_div_iff (parity_pos R R1 n).ne').2
    rw [mul_comm]
    exact A
  intro κ K
  rw [actual_theta_series U U1 K]
  simp_rw [Q]

theorem actual_Schur_from_Jacobi{u:ℝ}(U:0<u)(U1:u<1){N:ℕ}(NN:0<N)
    (Jacobi:∀κ:ℝ,|κ|≤1→theta4R (u^4)*pairedProduct (u^2) κ=weightedTheta u κ):
    theta4R (u^4)*measuredIndex u N=∑'n,correction (u^4) N n:=
  measured_all_orders U U1 NN (grand_from_Jacobi U U1 Jacobi)

#print axioms actual_pair_product
#print axioms grand_from_Jacobi
#print axioms actual_Schur_from_Jacobi
end AdS5CFT4.Localization.SchurGrand
