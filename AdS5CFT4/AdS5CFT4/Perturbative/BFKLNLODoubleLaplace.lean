import AdS5CFT4.Perturbative.BFKLNLOBetaIntegral
import AdS5CFT4.Perturbative.BFKLNLOTail
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Actual positive two-parameter integral for the selected NLO characteristic.
A second Laplace parameter supplies 1/(k+1/2). The full corrected
Φ(0,1/2) is −2 times an actual L¹ double integral after geometric
resummation. All limits are absolutely convergent. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.NLO
open Real MeasureTheory Set Filter
open scoped Topology

theorem actual_double_absolute :
    Summable (fun ij : ℕ×ℕ=>|alt ij.1 ij.2|/((ij.1:ℝ)+1/2)) := by
  simp_rw [alt_abs]
  apply (summable_prod_of_nonneg (f:=fun ij : ℕ×ℕ=>a ij.1 ij.2/((ij.1:ℝ)+1/2))
    (fun ij=>div_nonneg (a_pos ij.1 ij.2).le (by positivity))).mpr
  constructor
  · intro k
    change Summable (fun r:ℕ=>a k r/((k:ℝ)+1/2))
    exact (a_summable k).div_const ((k:ℝ)+1/2)
  · have E (k:ℕ) : (∑'r,a k r/((k:ℝ)+1/2))=(∑'r,a k r)/((k:ℝ)+1/2) := by
      simp only [div_eq_mul_inv,tsum_mul_right]
    change Summable (fun k:ℕ=>∑'r,a k r/((k:ℝ)+1/2))
    simp_rw [E]
    exact abs_outer_bound

def μ : Measure ℝ := volume.restrict (Ioi 0)
local instance : SFinite μ := by unfold μ;infer_instance
def line (k : ℕ) (u : ℝ) := Real.exp (-(((k:ℝ)+1/2)*u))
theorem line_mass (k : ℕ) : (∫u,line k u ∂μ)=1/((k:ℝ)+1/2) := by
  unfold μ line
  have P:0<(k:ℝ)+1/2:=by positivity
  simp_rw [←neg_mul]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr P)]
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]
theorem line_L1 (k : ℕ) : Integrable (line k) μ := by
  apply Integrable.of_integral_ne_zero
  rw [line_mass];positivity

def packed (k : ℕ) (x : ℝ×ℝ) := betaDensity k x.1*line k x.2
def packet (x : ℝ×ℝ) :=
  x.1*Real.exp (-x.1-x.2/2)/((1+Real.exp (-x.1))*(1-Real.exp (-(x.1+x.2))))

theorem packed_L1 (k : ℕ) : Integrable (packed k) (μ.prod μ) :=
  (betaDensity_L1 k).mul_prod (line_L1 k)

theorem packed_mass (k : ℕ) : (∫x,packed k x ∂μ.prod μ)=pTerm k := by
  unfold packed pTerm
  rw [integral_prod_mul,show (∫t,betaDensity k t ∂μ)=b k from betaDensity_mass k,line_mass]
  ring

theorem packet_sum {x : ℝ×ℝ} (T : 0<x.1) (U : 0<x.2) :
    HasSum (fun k=>packed k x) (packet x) := by
  have D:Real.exp (-(x.1+x.2))<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have H:= (hasSum_geometric_of_lt_one (Real.exp_pos _).le D).mul_left
    (x.1*Real.exp (-x.1-x.2/2)/(1+Real.exp (-x.1)))
  rw [show packet x=(x.1*Real.exp (-x.1-x.2/2)/(1+Real.exp (-x.1)))*
    (1-Real.exp (-(x.1+x.2)))⁻¹ by unfold packet;rw [div_eq_mul_inv,mul_inv_rev];ring]
  apply H.congr_fun;intro k
  unfold packed betaDensity lap line
  rw [←Real.exp_natCast_mul]
  have E: -(((k:ℝ)+1)*x.1)+ -(((k:ℝ)+1/2)*x.2)= -x.1-x.2/2+(k:ℝ)*(-(x.1+x.2)) := by ring
  have F : Real.exp (-(((k:ℝ)+1)*x.1))*Real.exp (-(((k:ℝ)+1/2)*x.2))=
      Real.exp (-x.1-x.2/2)*Real.exp ((k:ℝ)*(-(x.1+x.2))) := by
    rw [←Real.exp_add,←Real.exp_add,E]
  calc
    _=x.1*(Real.exp (-(((k:ℝ)+1)*x.1))*Real.exp (-(((k:ℝ)+1/2)*x.2)))/(1+Real.exp (-x.1)) := by ring
    _=x.1*(Real.exp (-x.1-x.2/2)*Real.exp ((k:ℝ)*(-(x.1+x.2))))/(1+Real.exp (-x.1)) := by rw [F]
    _=_ := by ring

theorem positive_ae : ∀ᵐx : ℝ×ℝ ∂μ.prod μ, x.1∈Ioi 0 ∧ x.2∈Ioi 0 := by
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u U
  exact ⟨T,U⟩

theorem packet_integral : (∫x,packet x ∂μ.prod μ)=P := by
  have E (k:ℕ) : (∫x,‖packed k x‖ ∂μ.prod μ)=pTerm k := by
    rw [←packed_mass]
    apply integral_congr_ae
    filter_upwards [positive_ae] with x T
    apply Real.norm_of_nonneg
    unfold packed betaDensity lap line
    exact mul_nonneg (div_nonneg (mul_nonneg (mem_Ioi.mp T.1).le (Real.exp_pos _).le) (by positivity)) (Real.exp_pos _).le
  have S:Summable (fun k=>∫x,‖packed k x‖ ∂μ.prod μ):=by simp_rw [E];exact p_summable
  have A:(fun x=>∑'k,packed k x)=ᵐ[μ.prod μ]packet := by
    filter_upwards [positive_ae] with x T
    exact (packet_sum (mem_Ioi.mp T.1) (mem_Ioi.mp T.2)).tsum_eq
  rw [←integral_congr_ae A,←integral_tsum_of_summable_integral_norm packed_L1 S]
  simp_rw [packed_mass]
  rfl
theorem packet_L1 : Integrable packet (μ.prod μ) := by
  apply Integrable.of_integral_ne_zero
  rw [packet_integral]
  exact P_bounds.1.ne'
theorem actual_phi_integral : phi0= -2*(∫x,packet x ∂μ.prod μ) := by
  rw [packet_integral,phi0_actual]

end AdS5CFT4.Perturbative.Regge.NLO
#print axioms AdS5CFT4.Perturbative.Regge.NLO.actual_phi_integral
#print axioms AdS5CFT4.Perturbative.Regge.NLO.packet_L1
