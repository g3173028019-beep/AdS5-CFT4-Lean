import AdS5CFT4.SUSY.BoxSquareRadial
import AdS5CFT4.SUSY.LadderTwoPeriod

/-! # Independent two-box contribution to the integrated correlator
Two separate Feynman parameters remain through angular integration.
Their coincident diagonal has zero product measure. The resulting positive
three-parameter integral yields the same ζ(5) period as the UD double
ladder: the equality is an output rather than an integration-by-parts
assumption about an unbounded four-dimensional domain.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.BoxSquared
open Localization.BoxAngular Localization.BoxRadial Localization.BoxParameter Localization.MassKernel BoxPeriod

def ls (r t:ℝ) := -log r-log t
def sj (r θ:ℝ) (v:ℝ×ℝ) := r*sin θ^2*param r θ v.1*param r θ v.2
def sslice (r:ℝ) := ∫ θ,r*sin θ^2*(smallBox r θ)^2 ∂angles

theorem li (r:ℝ):Integrable (ls r) μ := by
  have I:Integrable (fun t↦ -log r + logF 0 t) μ := (integrable_const _).add (int_log 0)
  change Integrable (fun t↦-log r-log t) μ
  simpa only [logF,pow_zero,one_mul,sub_eq_add_neg] using I

theorem jacob (r θ:ℝ) : r*sin θ^2*(smallBox r θ)^2 = ∫ v,sj r θ v ∂μ2 := by
  unfold smallBox sj
  rw [pow_two (∫t,param r θ t ∂μ),←integral_prod_mul,←integral_const_mul]
  apply integral_congr_ae;apply ae_of_all;intro v;ring

theorem joint_s {r:ℝ} (hr:r∈Ioo (0:ℝ) 1) :
    Integrable (Function.uncurry (sj r)) (angles.prod μ2) := by
  let C:=4*r/(1-r)^4
  let L:=fun v:ℝ×ℝ↦ ls r v.1*ls r v.2
  have IL:Integrable L μ2 := (li r).mul_prod (li r)
  have H:=(integrable_const C (μ:=angles)).mul_prod IL.norm
  apply H.mono' (by unfold Function.uncurry sj param D;fun_prop)
  have ha : ∀ᵐ x ∂angles.prod μ2,x.2.1∈Ioo (0:ℝ) 1 ∧ x.2.2∈Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae square_ae
  filter_upwards [ha] with x hx
  have R:=hr.1
  have A (v:ℝ) (hv:v∈Ioo (0:ℝ) 1) : r*v<r := by simpa using mul_lt_mul_of_pos_left hv.2 R
  have P (v:ℝ) (hv:v∈Ioo (0:ℝ) 1) : (1-r)^2≤D (r*v) x.1 :=
    den_le (mul_pos R hv.1).le (A _ hv).le hr.2 _
  have C0:0<(1-r)^2:=sq_pos_of_pos (sub_pos.mpr hr.2)
  have d := C0.trans_le (P _ hx.1)
  have e := C0.trans_le (P _ hx.2)
  have eqv : sj r x.1 x.2=(4*r)*sin x.1^2*L x.2/(D (r*x.2.1) x.1*D (r*x.2.2) x.1) := by unfold sj L ls param;ring
  change ‖sj r x.1 x.2‖≤ C*‖L x.2‖
  rw [eqv,norm_div,norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0≤4*r),
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (mul_pos d e).le]
  have B:sin x.1^2≤1 := by nlinarith only [sin_sq_add_cos_sq x.1,sq_nonneg (cos x.1)]
  calc _ ≤ (4*r)*1*‖L x.2‖/((1-r)^2*(1-r)^2) := by gcongr <;> first | exact P _ hx.1 | exact P _ hx.2
       _ = _ := by unfold C;ring

theorem distinct_ae : ∀ᵐ v∂μ2,v.1≠v.2 := by
  apply (Measure.ae_prod_iff_ae_ae (isClosed_eq (continuous_fst (Y:=ℝ)) continuous_snd).measurableSet.compl).mpr
  exact ae_of_all _ (fun x↦(μ.ae_ne x).mono (fun _ h↦h.symm))

theorem pair_angle {a b:ℝ} (ha:a∈Ioo (0:ℝ) 1) (hb:b∈Ioo (0:ℝ) 1) (d:a≠b) :
    (∫ θ,sin θ^2/(D a θ*D b θ) ∂angles)=π/(2*(1-a*b)) := by
  rw [angles,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le pi_pos.le]
  rcases lt_or_gt_of_ne d with h|h
  · simpa only [mul_comm (D b _),mul_comm b a] using double ha.1.le h hb.2
  · exact double hb.1.le h ha.2

theorem sangle {r:ℝ} (hr:r∈Ioo (0:ℝ) 1) : sslice r=π/2*∫ v,rad (r,v) ∂μ2 := by
  unfold sslice;simp_rw [jacob];rw [integral_integral_swap (joint_s hr),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [square_ae,distinct_ae] with v hv dne
  have A (t:ℝ) (h:t∈Ioo (0:ℝ) 1):r*t∈Ioo (0:ℝ) 1 := by
    refine ⟨mul_pos hr.1 h.1,(mul_lt_mul_of_pos_left h.2 hr.1).trans_le (by simpa using hr.2.le)⟩
  have d:r*v.1≠r*v.2 := by intro b;exact dne (mul_left_cancel₀ hr.1.ne' b)
  have E(θ:ℝ):sj r θ v=(4*r*ls r v.1*ls r v.2)*(sin θ^2/(D (r*v.1) θ*D (r*v.2) θ)) := by unfold sj ls param;ring
  simp_rw [E,integral_const_mul];rw [pair_angle (A _ hv.1) (A _ hv.2) d]
  unfold ls rad;dsimp;field_simp <;> ring

theorem inside : ∫r,sslice r ∂μ=5*π/2*moment 5 := by
  have I:Integrable rad μ3 := by
    by_contra bad;have H:=radial_period;rw [integral_undef bad] at H;linarith only [H,Ladder.pos_ζ]
  rw [integral_congr_ae ((ae_restrict_mem (μ:=volume) measurableSet_Ioo).mono (fun _ hr↦sangle hr)),
    integral_const_mul,←integral_prod _ I,radial_period];ring

theorem square_law {r:ℝ} (hr:1≤r):sslice r=(r^2)⁻¹*sslice r⁻¹ := by
  have R:0<r:=zero_lt_one.trans_le hr
  rw [sslice,sslice,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo;intro θ hθ
  change r*sin θ^2*(smallBox r θ)^2=(r^2)⁻¹*(r⁻¹*sin θ^2*(smallBox r⁻¹ θ)^2)
  rw [kelvin hθ.1 hθ.2 hr];field_simp

def squareGraph (r θ:ℝ) := D r θ/r^2 * (D r θ*(smallBox r θ)^2)
theorem measured_square : iTwo squareGraph = -40*moment 5 := by
  have I:Integrable sslice μ := by
    by_contra B;have H:=inside;rw [integral_undef B] at H;linarith only [H,mul_pos pi_pos Ladder.pos_ζ]
  have E (r:ℝ) (hr:0<r) : (∫ θ,r^3*sin θ^2/(D r θ)^2*squareGraph r θ ∂angles)=sslice r := by
    apply setIntegral_congr_fun measurableSet_Ioo;intro θ hθ
    change _*squareGraph r θ = _
    unfold squareGraph;field_simp [hr.ne',(dpos hθ.1 hθ.2 r).ne'] <;> ring
  have K:(∫r in Ioi (0:ℝ),∫ θ,r^3*sin θ^2/(D r θ)^2*squareGraph r θ ∂angles)=∫r in Ioi (0:ℝ),sslice r :=
    setIntegral_congr_fun measurableSet_Ioi (fun r hr↦E r hr)
  unfold iTwo
  rw [K,(full_of_kelvin sslice I (fun _ hr↦square_law hr)).2,inside];field_simp <;> ring

#print axioms measured_square
end AdS5CFT4.SUSY.BoxSquared
