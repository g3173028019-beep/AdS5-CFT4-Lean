import AdS5CFT4.Moduli.D3MagneticKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Distributional initial data for the magnetic heat kernel. A true
two-dimensional change of variables puts every bounded continuous test
function under a fixed Gaussian integrable dominating function. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real MeasureTheory Filter Set
open scoped Topology
abbrev Plane := ℝ×ℝ
def gaussian (v : Plane) := exp (-v.1^2)*exp (-v.2^2)
def scale (B s : ℝ) := sqrt (4*sinh (B*s)/(B*cosh (B*s)))

theorem gaussian_mass : (∫ v:Plane,gaussian v)=π := by
  have e := integral_prod_mul (μ:=(volume:Measure ℝ)) (ν:=volume)
    (fun x:ℝ↦exp (-1*x^2)) (fun x:ℝ↦exp (-1*x^2))
  rw [integral_gaussian,div_one,←sq,Real.sq_sqrt Real.pi_pos.le] at e
  simpa [gaussian,MeasureTheory.MeasureSpace.volume,neg_one_mul] using e

@[fun_prop] private theorem scale_cont {B:ℝ} (hb:0<B) : Continuous (scale B) := by
  unfold scale; fun_prop (disch := first | positivity | (intro x; positivity))

theorem plane_rescaling {B s:ℝ} (hb:0<B) (hs:0<s) (f:Plane→ℝ) :
    (∫ v:Plane,mkernel B s v.1 v.2*f v) =
    (1/(π*cosh (B*s)))*(∫ v:Plane,gaussian v*f (scale B s • v)) := by
  have sh := Real.sinh_pos_iff.mpr (mul_pos hb hs)
  have ch := Real.cosh_pos (B*s)
  have sc : 0<scale B s := by unfold scale; positivity
  have s2 : (scale B s)^2=4*sinh (B*s)/(B*cosh (B*s)) := Real.sq_sqrt (by positivity)
  have w : width B s*(scale B s)^2=1 := by rw [s2,width]; field_simp
  have a : amp B s*(scale B s)^2=1/(π*cosh (B*s)) := by rw [s2,amp]; field_simp
  have ee (v:Plane) : mkernel B s (scale B s*v.1) (scale B s*v.2)=amp B s*gaussian v := by
    unfold mkernel gaussian; rw [←exp_add]
    congr 2; linear_combination (norm:=ring_nf) -(v.1^2+v.2^2)*w
  have e := Measure.integral_comp_smul_of_nonneg volume
    (fun v:Plane↦mkernel B s v.1 v.2*f v) (scale B s) (hR:=sc.le)
  simp only [Module.finrank_prod,Module.finrank_self,show 1+1=2 by rfl,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,ee,mul_assoc,integral_const_mul] at e
  rw [←a]
  field_simp [sc.ne'] at e
  linear_combination -e

theorem magnetic_delta {B:ℝ} (hb:0<B) (f:Plane→ℝ) (hf:Continuous f) (A:ℝ)
    (bounded : ∀v, |f v|≤A) :
    Tendsto (fun s:ℝ↦∫ v:Plane,mkernel B s v.1 v.2*f v) (𝓝[>] 0) (𝓝 (f 0)) := by
  let g:=fun s:ℝ↦fun v:Plane↦gaussian v*f (scale B s • v)
  have ga : Integrable gaussian := Integrable.of_integral_ne_zero (by rw [gaussian_mass]; positivity)
  have gp (v:Plane) : 0≤gaussian v := by unfold gaussian; positivity
  have lim : Tendsto (fun s:ℝ↦∫ v:Plane,g s v) (𝓝[>] 0) (𝓝 (∫ v:Plane,gaussian v*f 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v↦gaussian v*A)
    · exact Filter.Eventually.of_forall fun s↦(show Continuous (g s) by dsimp [g,gaussian]; fun_prop).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun s↦Filter.Eventually.of_forall fun v↦by
        dsimp [g]; rw [abs_mul,abs_of_nonneg (gp v)]
        exact mul_le_mul_of_nonneg_left (bounded _) (gp v)
    · exact ga.mul_const A
    · apply Filter.Eventually.of_forall; intro v
      have c := (show Continuous (fun s↦g s v) by dsimp [g]; fun_prop (disch:=assumption)).continuousAt (x:=0)
      simpa [g,scale] using (c.continuousWithinAt (s:=Ioi 0)).tendsto
  rw [integral_mul_const,gaussian_mass] at lim
  have pre : Continuous (fun s:ℝ↦1/(π*cosh (B*s))) := by fun_prop (disch := first | positivity | (intro x; positivity))
  have h := ((pre.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)).tendsto.mul lim
  simp only [mul_zero,Real.cosh_zero,mul_one,one_div] at h
  rw [←mul_assoc,inv_mul_cancel₀ Real.pi_pos.ne',one_mul] at h
  apply h.congr'; filter_upwards [self_mem_nhdsWithin] with s hs
  simpa [g,one_div] using (plane_rescaling hb hs f).symm

#print axioms magnetic_delta
end AdS5CFT4.Moduli.Schwinger
