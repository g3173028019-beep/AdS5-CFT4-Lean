import AdS5CFT4.Moduli.LLMGreenKernel
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual LLM point kernel is an approximate identity on the
whole two-dimensional plane. Its exact exterior mass, not just a
power-counting bound, controls approach to black and white interiors. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real MeasureTheory Set Filter Metric
open scoped Topology
def rad(y r:ℝ):ℝ:=y^2/(π*(r^2+y^2)^2)
def K(y:ℝ)(p:ℂ):ℝ:=rad y ‖p‖
theorem K_components(y:ℝ)(p:ℂ):K y p=green p.re p.im y :=by
  rw [K,rad,Complex.sq_norm,Complex.normSq_apply];unfold green den;ring
def prim(y r:ℝ):ℝ:= -y^2/(2*π*(r^2+y^2))
theorem prim_d {y:ℝ}(hy:0<y)(r:ℝ):HasDerivAt (prim y) (r*rad y r) r:=by
  have den:0<r^2+y^2:=by positivity
  have dd:=(((hasDerivAt_id r).fun_pow 2).add_const (y^2)).const_mul (2*π)
  apply ((hasDerivAt_const r (-y^2)).div dd (by positivity)).congr_deriv
  unfold rad;norm_num;field_simp <;>ring
theorem prim_top(y:ℝ):Tendsto (prim y) atTop (𝓝 0):=by
  have power:Tendsto (fun t:ℝ↦t^2+y^2) atTop atTop:=tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (n:=2) (by decide))
  have inv:=tendsto_inv_atTop_zero.comp power
  have e:=inv.const_mul (-y^2/(2*π));simp only [mul_zero] at e
  apply e.congr;intro t;dsimp [prim];simp only [div_eq_mul_inv,mul_inv_rev];ring
theorem radial_int {y R:ℝ}(hy:0<y)(h:0≤R):
    IntegrableOn (fun t↦t*rad y t) (Ioi R) ∧
    (∫t in Ioi R,t*rad y t)=y^2/(2*π*(R^2+y^2)) :=by
  have d:=prim_d hy
  have non(t:ℝ)(ht:t∈Ioi R):0≤t*rad y t:=by have e:=h.trans_lt ht;unfold rad;positivity
  have ii:=integrableOn_Ioi_deriv_of_nonneg (d R).continuousAt.continuousWithinAt (fun t _↦d t) non (prim_top y)
  have eq:=integral_Ioi_of_hasDerivAt_of_tendsto (d R).continuousAt.continuousWithinAt (fun t _↦d t) ii (prim_top y)
  refine ⟨ii,eq.trans ?_⟩;unfold prim;ring
theorem K_int {y:ℝ}(hy:0<y):Integrable (K y) :=by
  apply (integrable_fun_norm_addHaar (volume:Measure ℂ)).mpr
  simpa only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul] using (radial_int hy (R:=0) le_rfl).1
theorem planar_radial(f:ℝ→ℝ):
    (∫z:ℂ,f ‖z‖)=2*π*(∫t in Ioi (0:ℝ),t*f t) :=by
  rw [integral_fun_norm_addHaar (volume:Measure ℂ),Measure.real,Complex.volume_ball]
  norm_num [smul_eq_mul,ENNReal.toReal_ofReal Real.pi_pos.le];ring
theorem K_mass {y:ℝ}(hy:0<y):(∫z:ℂ,K y z)=1 :=by
  rw [show K y=fun z:ℂ↦rad y ‖z‖ from rfl,planar_radial,(radial_int hy (R:=0) le_rfl).2]
  field_simp <;> ring
theorem K_tail {y R:ℝ}(hy:0<y)(h:0≤R):
    (∫ z in {z:ℂ|R<‖z‖},K y z)=y^2/(R^2+y^2) :=by
  have me:MeasurableSet {z:ℂ|R<‖z‖}:=isOpen_lt continuous_const continuous_norm |>.measurableSet
  rw [←integral_indicator me]
  have eq:({z:ℂ|R<‖z‖}.indicator (K y))=fun z:ℂ↦((Ioi R).indicator (rad y)) ‖z‖:=rfl
  rw [eq,planar_radial]
  have q:(fun t:ℝ↦t*(Ioi R).indicator (rad y) t)=(Ioi R).indicator (fun t↦t*rad y t):=by
    funext t;by_cases ht:R<t <;> simp [Set.indicator,ht]
  rw [q,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi, max_eq_right h,(radial_int hy h).2]
  have po:0<R^2+y^2:=by positivity
  field_simp <;>ring
#print axioms K_mass
#print axioms K_tail
end AdS5CFT4.Moduli.LLM
