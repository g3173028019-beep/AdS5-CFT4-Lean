import AdS5CFT4.Gauge.CurrentCylinderMixed
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
/-! Actual derivative under measured S³ polar projection. Both
the kernel and its parameter derivative are continuous on a
compact positive separation band, giving a finite integrable
majorant rather than a termwise formal Ward differentiation. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder
open Real Set Filter MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Protected.GlobalCylinder (gegenOne sine_identity)

def polar(C:ℝ)(l:ℕ)(c θ:ℝ):ℝ:=
    S (l+1) θ*sin θ*density C c θ
def polarC(C:ℝ)(l:ℕ)(c θ:ℝ):ℝ:=
    S (l+1) θ*sin θ*densityC C c θ
lemma polar_jet {c:ℝ}(cp:1<c)(C:ℝ)(l:ℕ)(θ:ℝ):
    HasDerivAt (fun t=>polar C l t θ) (polarC C l c θ) c:=
  (density_deriv_c cp C θ).const_mul _
lemma polar_cont {c:ℝ}(cp:1<c)(C:ℝ)(l:ℕ):Continuous (polar C l c):=by
  have A:Continuous (D c):=continuous_const.sub continuous_cos
  have N:Continuous (fun θ=>C*(c*cos θ-1)):=by fun_prop
  exact ((S_cont _).mul continuous_sin).mul
    (N.div (continuous_const.mul (A.pow 4)) (fun θ=>mul_ne_zero (by norm_num) (pow_ne_zero _ (D_pos cp θ).ne')))
lemma polarC_cont {c:ℝ}(cp:1<c)(C:ℝ)(l:ℕ):Continuous (polarC C l c):=by
  have A:Continuous (D c):=continuous_const.sub continuous_cos
  have N:Continuous (fun θ=>C*(4-3*c*cos θ-cos θ^2)):=by fun_prop
  exact ((S_cont _).mul continuous_sin).mul
    (N.div (continuous_const.mul (A.pow 5)) (fun θ=>mul_ne_zero (by norm_num) (pow_ne_zero _ (D_pos cp θ).ne')))
lemma polarC_joint {u v:ℝ}(up:1<u)(C:ℝ)(l:ℕ):
    ContinuousOn (fun p:ℝ×ℝ=>polarC C l p.1 p.2) (Icc u v ×ˢ Icc 0 π):=by
  have A:Continuous (fun p:ℝ×ℝ=>D p.1 p.2):=continuous_fst.sub (continuous_cos.comp continuous_snd)
  have N:Continuous (fun p:ℝ×ℝ=>C*(4-3*p.1*cos p.2-cos p.2^2)):=by fun_prop
  have B:Continuous (fun p:ℝ×ℝ=>S (l+1) p.2*sin p.2):=
    ((S_cont _).comp continuous_snd).mul (continuous_sin.comp continuous_snd)
  exact B.continuousOn.mul (N.continuousOn.div (continuous_const.mul (A.pow 5)).continuousOn
    (fun p hp=>mul_ne_zero (by norm_num) (pow_ne_zero _ (D_pos (up.trans_le hp.1.1) p.2).ne')))

theorem literal_projection(C c:ℝ)(l:ℕ):
    projection C c l=4*π/(l+1)*(∫θ in (0:ℝ)..π,polar C l c θ):=by
  unfold projection
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [show gegenOne l (cos θ)*sin θ^2=(gegenOne l (cos θ)*sin θ)*sin θ by ring,sine_identity]
  rfl

theorem compact_polar_bound {u v c:ℝ}(up:1<u)(uc:u<c)(cv:c<v)(C:ℝ)(l:ℕ):
    ∃M:ℝ, ∀θ∈Icc 0 π,∀x∈Ioo u v,‖polarC C l x θ‖≤M:=by
  refine ⟨|C| *(5+3*v)/(8*(u-1)^5),?_⟩
  intro θ hθ x hx
  have xp:0<x:=by linarith [hx.1]
  have dx:0<D x θ:=D_pos (up.trans hx.1) θ
  have Dlo:u-1≤D x θ:=by unfold D;linarith [cos_le_one θ,hx.1]
  have Dpow:(8:ℝ)*(u-1)^5≤8*(D x θ)^5:=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) Dlo _) (by norm_num)
  have C2:|cos θ^2|≤1:=by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _) 
  have num:|4-3*x*cos θ-cos θ^2|≤5+3*v:=by
    calc
      _≤|4-3*x*cos θ|+|cos θ^2|:=abs_sub _ _
      _≤(4+|3*x*cos θ|)+1:=by
        have Q:=abs_sub (4:ℝ) (3*x*cos θ)
        rw [abs_of_nonneg (by norm_num:(0:ℝ)≤4)] at Q
        linarith
      _≤_:=by
        rw [abs_mul,abs_of_pos (show 0<(3:ℝ)*x by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (abs_cos_le_one θ) (show 0≤(3:ℝ)*x by positivity),hx.2]
  have P:|S (l+1) θ| *|sin θ| ≤1:=by
    unfold S
    simpa only [one_mul] using mul_le_mul (abs_sin_le_one (((l:ℝ)+1)*θ)) (abs_sin_le_one θ) (abs_nonneg _) zero_le_one
  unfold polarC densityC
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_div,abs_mul,abs_of_pos (show 0<(8:ℝ)*(D x θ)^5 by positivity)]
  calc
    _≤1*(|C| *(5+3*v)/(8*(D x θ)^5)):=by
      apply mul_le_mul P (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left num (abs_nonneg _)) (by positivity))
      · positivity
      · norm_num
    _≤_:=by
      rw [one_mul]
      have vp:0<v:=by linarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) Dpow

set_option maxHeartbeats 300000 in
theorem actual_projection_deriv {c:ℝ}(cp:1<c)(C:ℝ)(l:ℕ):
    HasDerivAt (projection C · l) (4*π/(l+1)*(∫θ in (0:ℝ)..π,polarC C l c θ)) c:=by
  let u:ℝ:=(c+1)/2
  let v:ℝ:=c+1
  have up:1<u:=by dsimp [u];linarith
  have uc:u<c:=by dsimp [u];linarith
  have cv:c<v:=by dsimp [v];linarith
  obtain ⟨M,B⟩:=compact_polar_bound up uc cv C l
  let μ:=volume.restrict (Ioc (0:ℝ) π)
  have V:Ioo u v∈𝓝 c:=Ioo_mem_nhds uc cv
  have e:∀ᶠt:ℝ in 𝓝 c,AEStronglyMeasurable (polar C l t) μ:=
    Filter.Eventually.mono V (fun t ht=>(polar_cont (up.trans ht.1) C l).aestronglyMeasurable)
  have I:Integrable (polar C l c) μ:=(intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mp
    ((polar_cont cp C l).intervalIntegrable _ _)
  have EB:∀ᵐθ ∂μ,∀x∈Ioo u v,‖polarC C l x θ‖≤M:=
    (ae_restrict_mem measurableSet_Ioc).mono (fun θ ht x hx=>B θ ⟨ht.1.le,ht.2⟩ x hx)
  have J:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=polar C l) (F':=polarC C l) (s:=Ioo u v) (bound:=fun _=>M) V e I
    (polarC_cont cp C l).aestronglyMeasurable EB (integrable_const _)
    (Eventually.of_forall fun θ x hx=>polar_jet (up.trans hx.1) C l θ)
  simp_rw [intervalIntegral.integral_of_le pi_pos.le]
  convert J.2.const_mul (4*π/(l+1)) using 1
  funext t
  rw [literal_projection,intervalIntegral.integral_of_le pi_pos.le]

theorem actual_projected_time {s:ℝ}(sp:0<s)(C:ℝ)(l:ℕ):
    HasDerivAt (fun t=>projection C (cosh t) l)
      (sinh s*(4*π/(l+1)*(∫θ in (0:ℝ)..π,polarC C l (cosh s) θ))) s:=by
  obtain ⟨_,_,cp,_⟩:=actual_radial_time sp
  convert (actual_projection_deriv cp C l).comp s (hasDerivAt_cosh s) using 1 <;> first | rfl | ring
#print axioms actual_projection_deriv
#print axioms actual_projected_time
end AdS5CFT4.Gauge.CurrentCylinder
