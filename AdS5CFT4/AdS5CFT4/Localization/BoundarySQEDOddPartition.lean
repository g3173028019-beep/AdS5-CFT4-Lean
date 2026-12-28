import AdS5CFT4.Localization.BoundarySQEDOddGaussian
/-! Full all-odd finite-rank HS⁴ integral for linking numbers
(1,N−1), directly from the original node and outer Weyl measure.
The exact answer uses the unsorted physical odd-source alternant
with its sign. All real widths; no S transformation invoked. -/
noncomputable section
open Real Finset Matrix MeasureTheory
namespace AdS5CFT4.Localization.BoundarySQED
open BoundaryNeumann
theorem unitScale {n:ℕ}(σ:ℝ)(h x:cartan n):
    unitPair h (σ•x)=σ^(n.choose 2)*unitPair (σ•h) x:=by
  unfold unitPair alternant
  rw [det_scale]
  have E:Matrix.of (fun i j:Fin n↦exp (h j*(σ•x) i))=Matrix.of (fun i j:Fin n↦exp ((σ•h) j*x i)):=by
    ext i j
    simp only [Matrix.of_apply,Pi.smul_apply,smul_eq_mul]
    congr 1;ring
  rw [E]
  ring
theorem oddScale(m:ℕ)(M : 0 < m){σ:ℝ}(S:0<σ)(x:cartan (2*m+1)):
    oddRaw m σ (σ•x)=(signFactor m/2*σ^((2*m+1).choose 2))*
      (gweight x*unitPair (σ•oddSource m) x):=by
  rw [rawOddReduce m M,halfsq_scale,unitScale]
  unfold gweight
  rw [show -(σ^2*halfsq x)/σ^2=-(halfsq x) by field_simp [S.ne']]
  ring
theorem oddOuterI(m:ℕ)(M : 0 < m){σ:ℝ}(S:0<σ):Integrable (oddRaw m σ) volume:=by
  rw [←integrable_comp_smul_iff volume _ S.ne']
  simp_rw [oddScale m M S]
  exact (volumeI _ (pairI _)).const_mul _
def oddPartition(m:ℕ)(σ:ℝ):ℝ:=(∫x:cartan (2*m+1),oddRaw m σ x)/((2*m+1).factorial:ℝ)
theorem oddPartitionExact(m:ℕ)(M : 0 < m){σ:ℝ}(S:0<σ):
    oddPartition m σ=signFactor m/2*σ^(2*m+1+2*((2*m+1).choose 2))*
      sqrtTwoPi^(2*m+1)*exp (halfsq (σ•oddSource m))*(vandermonde (oddSource m)).det:=by
  have V:=Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan (2*m+1)))
    (oddRaw m σ) (inv_nonneg.mpr S.le)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_inv,smul_eq_mul] at V
  simp_rw [oddScale m M S,integral_const_mul] at V
  rw [volumeUnit,pair_exact,det_scale,inv_pow] at V
  unfold oddPartition
  rw [pow_add,pow_mul]
  have P:((2*m+1).factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero _
  field_simp [S.ne',P] at V ⊢
  <;>linear_combination -V
theorem oddPartitionPower(m:ℕ):2*m+1+2*((2*m+1).choose 2)=(2*m+1)^2:=by
  have H:=BoundaryNeumann.degree (2*m+1)
  exact_mod_cast (show ((2*m+1+2*((2*m+1).choose 2):ℕ):ℝ)=(((2*m+1)^2:ℕ):ℝ) by push_cast;rw [H];push_cast;ring)
#print axioms oddOuterI
#print axioms oddPartitionExact
end AdS5CFT4.Localization.BoundarySQED
