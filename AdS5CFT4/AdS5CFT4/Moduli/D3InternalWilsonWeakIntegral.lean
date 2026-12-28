import AdS5CFT4.Moduli.D3InternalWilsonFull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Independently at weak coupling, the free four-dimensional Euclidean
massless propagator between two lines separated by distance d is
1/[4π²((t−s)²+d²)]. Compute its actual two-time integral at finite
length T, then the long-time readout. No analytic continuation of the
strong-coupling string formula or angular guess. -/
noncomputable section
namespace AdS5CFT4.Moduli.InternalWilson.Weak
open Real Set Filter MeasureTheory
open scoped Interval Topology

def timeKernel (d t s : ℝ) : ℝ := 1/((t-s)^2+d^2)
def timeExchange (d T : ℝ) : ℝ := ∫ t in (0:ℝ)..T,∫ s in (0:ℝ)..T,timeKernel d t s

theorem inner_primitive {d : ℝ} (dp : 0 < d) (t s : ℝ) :
    HasDerivAt (fun u ↦ arctan ((u-t)/d)/d) (timeKernel d t s) s := by
  have H := ((hasDerivAt_id (s:ℝ)).sub_const t).div_const d
  have A := ((hasDerivAt_arctan ((s-t)/d)).comp s H).div_const d
  apply A.congr_deriv
  unfold timeKernel
  have P : 0 < 1+((s-t)/d)^2 := by positivity
  have Q : 0 < (t-s)^2+d^2 := by positivity
  field_simp [dp.ne',P.ne',Q.ne'] <;>ring

theorem inner_exchange {d : ℝ} (dp : 0 < d) (t T : ℝ) :
    (∫ s in (0:ℝ)..T,timeKernel d t s) =
      (arctan ((T-t)/d)+arctan (t/d))/d := by
  have C : Continuous (timeKernel d t) := by
    unfold timeKernel
    have D : Continuous (fun s : ℝ ↦ (t-s)^2+d^2) := by fun_prop
    exact continuous_const.div D (fun s ↦ (show 0<(t-s)^2+d^2 by positivity).ne')
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ inner_primitive dp t s)
    (C.intervalIntegrable 0 T)
  rw [E]
  have H : (0-t)/d= -(t/d) := by ring
  rw [H,Real.arctan_neg]
  ring

theorem finite_timeExchange {d : ℝ} (dp : 0 < d) (T : ℝ) :
    timeExchange d T=(2/d)*(∫ t in (0:ℝ)..T,arctan (t/d)) := by
  unfold timeExchange
  simp_rw [inner_exchange dp]
  have C : Continuous (fun t : ℝ ↦ arctan (t/d)) :=
    continuous_arctan.comp (continuous_id.div_const d)
  have D : Continuous (fun t : ℝ ↦ arctan ((T-t)/d)) :=
    continuous_arctan.comp ((continuous_const.sub continuous_id).div_const d)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (D.intervalIntegrable 0 T) (C.intervalIntegrable 0 T)]
  have R:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=T)
    (fun t : ℝ ↦ arctan (t/d)) T
  simp only [sub_self,sub_zero] at R
  -- beta/pointwise coercion functions are the literal same integrand.
  change (∫ x in (0:ℝ)..T,arctan ((T-x)/d)) = _ at R
  rw [R]
  ring

theorem scaled_timeExchange {d T : ℝ} (dp : 0 < d) (Tp : 0 < T) :
    timeExchange d T/T=(2/d)*(∫ u in (0:ℝ)..1,arctan ((T*u)/d)) := by
  rw [finite_timeExchange dp]
  have R:=intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun u : ℝ ↦ arctan (u/d)) Tp.ne'
  simp only [mul_zero,mul_one,smul_eq_mul] at R
  change (∫ u in (0:ℝ)..1,arctan ((T*u)/d)) = _ at R
  rw [R];ring

/-- The local time kernel is integrated over both actual finite line
segments. The long-line limit is π/d, before inserting the free
propagator normalization 1/(4π²). -/
theorem long_timeExchange {d : ℝ} (dp : 0 < d) :
    Tendsto (fun T ↦ timeExchange d T/T) atTop (𝓝 (Real.pi/d)) := by
  have L := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (l:=(atTop:Filter ℝ)) (F:=fun T u : ℝ ↦ arctan ((T*u)/d))
    (f:=fun _ : ℝ ↦ Real.pi/2) (fun _ : ℝ ↦ Real.pi/2)
    (.of_forall fun T ↦ (by fun_prop : Continuous (fun u : ℝ ↦ arctan ((T*u)/d))).aestronglyMeasurable)
    (.of_forall fun T ↦ .of_forall fun u ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩).le)
    (integrable_const _) ?_
  · have E : (∫ _ : ℝ,Real.pi/2 ∂volume.restrict (Ioc (0:ℝ) 1))=Real.pi/2 := by
      rw [←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const]
      simp
    rw [E] at L
    have T:=L.const_mul (2/d)
    have H:(2/d)*(Real.pi/2)=Real.pi/d:=by ring
    rw [H] at T
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [scaled_timeExchange dp hT,intervalIntegral.integral_of_le zero_le_one]
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u U
    have H : Tendsto (fun T : ℝ ↦ (T*u)/d) atTop atTop := by
      have E : (fun T : ℝ ↦ (T*u)/d) = fun T ↦ (u/d)*T := by funext T;ring
      rw [E]
      exact (tendsto_const_mul_atTop_of_pos (div_pos U.1 dp)).mpr tendsto_id
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp H

#print axioms inner_exchange
#print axioms finite_timeExchange
#print axioms long_timeExchange
end AdS5CFT4.Moduli.InternalWilson.Weak
