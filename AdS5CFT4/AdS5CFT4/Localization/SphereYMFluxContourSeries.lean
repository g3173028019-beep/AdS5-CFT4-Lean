import AdS5CFT4.Localization.WindingContourCoefficient
/-! For the compact positive heat model the Laguerre argument is positive,
so the usual coefficient generating series has *alternating* powers.
We establish the true norm comparison for signed real c instead of
using positivity of the physical polynomial. -/
noncomputable section
open Real Complex Finset Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.SphereYMHeat
open HighWinding
theorem genTerm_signed_norm (c : ℝ) (z : ℂ) (p : ℕ×ℕ) :
    ‖genTerm c z p‖=genMajor |c| ‖z‖ p := by
  simp only [genTerm,genMajor,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
theorem genTerm_signed_summable (c : ℝ) {z : ℂ} (hz : ‖z‖<1) :
    Summable (genTerm c z) := by
  apply Summable.of_norm_bounded (major_summable (abs_nonneg c) (norm_nonneg z) hz)
  intro p;rw [genTerm_signed_norm]
private theorem signed_row (c : ℝ) {z : ℂ} (hz : ‖z‖<1) (m : ℕ) :
    HasSum (fun j : ℕ ↦ genTerm c z (m,j))
      (((c:ℂ)*z)^m/m.factorial/(1-z)^(m+2)) := by
  convert (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=ℂ) (m+1) hz).mul_left ((c:ℂ)^m/m.factorial*z^m) using 1
  · ext j;unfold genTerm;rw [pow_add,show j+m+1=j+(m+1) by omega];ring
  · rw [mul_pow];ring
theorem signed_generating (c : ℝ) {z : ℂ} (hz : ‖z‖<1) :
    (∑' p, genTerm c z p) = (1-z)⁻¹^2*Complex.exp ((c:ℂ)*z/(1-z)) := by
  have Z : 1-z≠0 := by
    intro h
    have e:z=1:=by linear_combination -h
    simp [e] at hz
  rw [(genTerm_signed_summable c hz).tsum_prod]
  have E (m : ℕ) : (∑' j, genTerm c z (m,j))=
      (1-z)⁻¹^2*((((c:ℂ)*z/(1-z)))^m/m.factorial) := by
    rw [(signed_row c hz m).tsum_eq,pow_add,div_pow,inv_pow]
    field_simp [Z]
  simp_rw [E]
  rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp ((c:ℂ)*z/(1-z))).tsum_eq,Complex.exp_eq_exp_ℂ]
theorem signed_mode_norm (c : ℝ) {r : ℝ} (hr : 0≤r) (n : ℕ) (p : ℕ×ℕ) (t : ℝ) :
    ‖contourMode c r n p t‖=genMajor |c| r p := by
  rw [contourMode,norm_mul,wave_norm,mul_one,genTerm_signed_norm,circleZ_norm hr]
theorem signed_mode_i (c : ℝ) {r : ℝ} (hr : 0≤r) (n : ℕ) (p : ℕ×ℕ) :
    Integrable (contourMode c r n p) cut := by
  exact Integrable.mono' (integrable_const (genMajor |c| r p)) (mode_cont c r n p).aestronglyMeasurable
    (Eventually.of_forall fun t↦le_of_eq (signed_mode_norm c hr n p t))
theorem signed_norm_integrals (c : ℝ) {r : ℝ} (hr : 0≤r) (hr' : r<1) (n : ℕ) :
    Summable (fun p : ℕ×ℕ ↦ ∫t, ‖contourMode c r n p t‖ ∂cut) := by
  have E (p : ℕ×ℕ) : (∫t, ‖contourMode c r n p t‖ ∂cut)=(∫t, ‖contourMode |c| r n p t‖ ∂cut) := by
    simp_rw [signed_mode_norm c hr n,mode_norm (abs_nonneg c) hr n]
  simp_rw [E]
  exact norm_integrals_sum (abs_nonneg c) hr hr' n
theorem signed_integrated_series (c : ℝ) {r : ℝ} (hr : 0≤r) (hr' : r<1) (n : ℕ) :
    (∫t, (1-circleZ r t)⁻¹^2*Complex.exp ((c:ℂ)*circleZ r t/(1-circleZ r t))*wave (-(n:ℤ)) t ∂cut)
    =∑' p : ℕ×ℕ,if p.1+p.2=n then (2*π:ℂ)*(genMajor c r p:ℂ) else 0 := by
  have E(t:ℝ):(∑' p,contourMode c r n p t)=
    (1-circleZ r t)⁻¹^2*Complex.exp ((c:ℂ)*circleZ r t/(1-circleZ r t))*wave (-(n:ℤ)) t := by
    unfold contourMode;rw [tsum_mul_right,signed_generating c (by rwa [circleZ_norm hr])]
  simp_rw [←E]
  rw [←integral_tsum_of_summable_integral_norm (signed_mode_i c hr n) (signed_norm_integrals c hr hr' n)]
  simp_rw [mode_integral]
/- Same finite diagonal selection as WindingContourCoefficient, in which
the helper was private. All signs of c are retained by the actual powers. -/
private theorem signed_diagonal_sum (c r : ℝ) (n : ℕ) :
    (∑' p : ℕ×ℕ, if p.1+p.2=n then (2*π:ℂ)*(genMajor c r p:ℂ) else 0)=
      (2*π:ℂ)*(r:ℂ)^n*(associatedAtNeg (n+1) c:ℂ) := by
  classical
  rw [tsum_eq_sum (s:=range (n+1) ×ˢ range (n+1))]
  · rw [sum_product]
    have row (m : ℕ) (hm : m∈range (n+1)) :
        (∑ j ∈ range (n+1), if m+j=n then (2*π:ℂ)*(genMajor c r (m,j):ℂ) else 0)=
          (2*π:ℂ)*(r:ℂ)^n*(((n+1).choose (m+1):ℂ)*(c:ℂ)^m/m.factorial) := by
      have M := mem_range.mp hm
      rw [sum_eq_single (n-m)]
      · rw [if_pos (by omega : m+(n-m)=n)]
        unfold genMajor
        simp only [Prod.fst,Prod.snd]
        rw [show n-m+m+1=n+1 by omega,show m+(n-m)=n by omega]
        push_cast;ring
      · intro j _ hj
        rw [if_neg (by omega : m+j≠n)]
      · intro J
        exact (J (mem_range.mpr (by omega))).elim
    rw [associatedAtNeg,Complex.ofReal_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [row m hm]
    push_cast;ring
  · intro p hp
    rw [if_neg]
    intro H
    exact hp (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
theorem signed_exact_coefficient (c : ℝ) {r : ℝ} (hr : 0≤r) (hr' : r<1) (n : ℕ) :
    (∫t, (1-circleZ r t)⁻¹^2*Complex.exp ((c:ℂ)*circleZ r t/(1-circleZ r t))*wave (-(n:ℤ)) t ∂cut)
      = (2*π:ℂ)*(r:ℂ)^n*(associatedAtNeg (n+1) c:ℂ) := by
  rw [signed_integrated_series c hr hr',signed_diagonal_sum]
#print axioms signed_exact_coefficient
#print axioms signed_integrated_series
end AdS5CFT4.Localization.SphereYMHeat
