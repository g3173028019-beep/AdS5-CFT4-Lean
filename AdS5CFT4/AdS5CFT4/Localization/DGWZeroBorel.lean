import AdS5CFT4.Localization.DGWZeroKernel
import AdS5CFT4.Localization.DGWZeroGauge
import AdS5CFT4.Localization.DGWIntegrationByParts
/-! # Exact convergent Borel-Gaussian transform at every coupling
Each Matsubara term comes from the measured Barnes determinant. Only after
real integration by parts does its actual density coincide with the
candidate vertical lattice kernel. -/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWZeroBorel
open DGWLattice DGWZeroKernel DGWZeroGauge DGWRadial
def V (z : ℝ) := ∫t in Ioi (0:ℝ),B₂ t/sqrt t*exp (-z*t)

theorem square (z : ℝ) : V z=∫r : ℝ,e z r*B₂ (r^2) := by
  have H := square_chart (fun t ↦B₂ t*exp (-z*t))
  have C : (∫r : ℝ,e z r*B₂ (r^2))=2*∫r in Ioi (0:ℝ),e z r*B₂ (r^2) := by
    have A := integral_comp_abs (f:=fun r : ℝ ↦exp (-z*r^2)*B₂ (r^2));simpa [e,sq_abs] using A
  rw [V,C];convert H using 1
  · apply setIntegral_congr_fun measurableSet_Ioi;intro t _;ring
  · rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro r _;unfold e;ring

theorem shape_bound (r : ℝ) : |shape r|≤1 := by
  unfold shape;rw [abs_div,abs_of_pos (by positivity : 0<(1+r^2)^4),div_le_one (by positivity)]
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤r^4)]
  have b : |1-r^2|≤1+r^2 := abs_le.2 ⟨by linarith,by nlinarith only [sq_nonneg r]⟩
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0≤r^4)).trans;apply sub_nonneg.mp;ring_nf;positivity

theorem weighted_eq {z : ℝ} (hz : 0<z) :
    12*z*(∫r : ℝ,e z r*shape r)=2*V z := by
  have E (r : ℝ) : HasDerivAt (e z) ((-2*z*r)*e z r) r := by
    apply ((((hasDerivAt_id' r).pow 2).const_mul (-z)).exp).congr_deriv;unfold e;simp;ring
  have D (r : ℝ) : HasDerivAt (fun x ↦e z x*primitive x)
      (2*(e z r*B₂ (r^2))-12*z*(e z r*shape r)) r := by
    apply ((E r).fun_mul (primitive_deriv r)).congr_deriv;unfold primitive shape;ring
  have is := DGWIntegrationByParts.weighted_i hz (f:=shape) (by unfold shape;fun_prop) shape_bound
  have ib := DGWIntegrationByParts.weighted_i hz (M:=48) (f:=fun r ↦B₂ (r^2)) (by fun_prop) (fun r ↦by
    apply (tail_bound (sq_nonneg r)).trans;apply (div_le_iff₀ (by positivity : 0<(1+r^2)^2)).2
    nlinarith only [sq_nonneg r,sq_nonneg (r^2)])
  have P : Tendsto (e z) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp;simpa [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hz).2 (tendsto_pow_atTop (by decide : 2≠0)))
  have U : Tendsto (fun r ↦e z r*primitive r) atTop (𝓝 0) := by simpa using P.mul primitive_decay
  have Z : Tendsto (fun r ↦e z r*primitive r) atBot (𝓝 0) := by
    have T := (U.comp tendsto_neg_atBot_atTop).neg;convert T using 1
    · funext r;unfold e primitive;simp;ring
    · simp
  have J := integral_of_hasDerivAt_of_tendsto D ((ib.const_mul 2).sub (is.const_mul (12*z))) Z U
  rw [integral_sub (ib.const_mul 2) (is.const_mul _),integral_const_mul,integral_const_mul,sub_self] at J
  rw [square];linarith only [J]

theorem per_mode {Y : ℝ} (hY : 0<Y) (j : ℕ) :
    part j (1/(2*sqrt Y))=2*pref Y*V ((MassKernel.p j)^2*Y) := by
  rw [measured hY]
  have E := weighted_eq (mul_pos (sq_pos_of_pos (MassKernel.p_pos j)) hY)
  linear_combination (pref Y)*E

theorem zero_gauge {Y : ℝ} (hY : 0<Y) :
    MassModular.G 2 (1/(2*sqrt Y))=2*pref Y*∑' j,V ((MassKernel.p j)^2*Y) := by
  rw [←(summation _).tsum_eq];simp_rw [per_mode hY];rw [tsum_mul_left]

#print axioms zero_gauge
end AdS5CFT4.Localization.DGWZeroBorel
