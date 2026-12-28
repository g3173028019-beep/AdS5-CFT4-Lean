import AdS5CFT4.Perturbative.HagedornPermutedSum
/-! # Signed thermal trace of the simple two-letter vertex for arbitrary winding

The first winding is precisely the positive character trace. Higher
windings have alternating fermion signs; bound them by the positive
trace at a fixed b<1 using the actual minimum twice-dimension.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Hagedorn
open scoped InnerProductSpace
variable {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def signedDiagTerm (S : ThermalInput α V) (y : ℝ) (k : ℕ) (p : α×α) : ℂ :=
  windingWeight y k (S.twiceEnergy p.1)*windingWeight y k (S.twiceEnergy p.2)*
    (‖S.rootVec p‖^2:ℝ)

def signedTrace (S : ThermalInput α V) (y : ℝ) (k : ℕ) :=
  ∑' p:α×α,signedDiagTerm S y k p

theorem simple_term_bound (S : ThermalInput α V) {y b : ℝ}
    (hy : 0≤y) (hb : y≤b) (h1 : b≤1) (k : ℕ) (p : α×α) :
    ‖signedDiagTerm S y k p‖≤(b^4)^k*diagonalWeight S b p := by
  have b0 := hy.trans hb
  have K := weight_bound hy hb h1 k _ (S.energy_min p.1)
  have M := weight_bound hy hb h1 k _ (S.energy_min p.2)
  simp only [signedDiagTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖S.rootVec p‖)]
  calc
    _≤(((b^2)^k*b^(S.twiceEnergy p.1))*((b^2)^k*b^(S.twiceEnergy p.2)))*‖S.rootVec p‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul K M (norm_nonneg _) (by positivity)) (sq_nonneg _)
    _=_ := by
      unfold diagonalWeight
      rw [pow_add,show b^4=b^2*b^2 by ring,mul_pow]
      ring

theorem signed_trace_bound (S : ThermalInput α V) {y b : ℝ} (hy : 0≤y) (hb : y≤b) (h1 : b<1) (k : ℕ) :
    ‖signedTrace S y k‖≤(b^4)^k*physicalTrace b := by
  have D : HasSum (diagonalWeight S b) (physicalTrace b) := S.trace_identity b (hy.trans hb) h1
  have G := D.mul_left ((b^4)^k)
  have J : Summable (fun p:α×α=>‖signedDiagTerm S y k p‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (simple_term_bound S hy hb h1.le k) G.summable
  unfold signedTrace
  calc
    _≤∑' p:α×α,‖signedDiagTerm S y k p‖ := norm_tsum_le_tsum_norm J
    _≤∑' p:α×α,(b^4)^k*diagonalWeight S b p := J.tsum_le_tsum (simple_term_bound S hy hb h1.le k) G.summable
    _=_ := G.tsum_eq

theorem first_winding (S : ThermalInput α V) {y : ℝ} (hy : 0≤y) (h : y<1) :
    signedTrace S y 0=(physicalTrace y:ℂ) := by
  have D : HasSum (diagonalWeight S y) (physicalTrace y) := S.trace_identity y hy h
  have H := Complex.hasSum_ofReal.mpr D
  unfold signedTrace
  have E (p : α×α) : signedDiagTerm S y 0 p=(diagonalWeight S y p:ℂ) := by
    unfold signedDiagTerm windingWeight diagonalWeight
    simp only [pow_zero,one_mul,zero_add,pow_one,Complex.ofReal_mul,Complex.ofReal_pow,pow_add]
  simp_rw [E]
  exact H.tsum_eq

#print axioms signed_trace_bound
#print axioms first_winding
end AdS5CFT4.Perturbative.Hagedorn
