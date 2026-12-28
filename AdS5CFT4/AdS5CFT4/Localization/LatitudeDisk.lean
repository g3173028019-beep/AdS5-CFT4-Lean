import AdS5CFT4.Localization.WilsonDisk
/-! # A truly internal S⁵ cap on the AdS circular worldsheet
In unit-radius Poincaré z coordinates the AdS part is the usual hemisphere.
The new field s=cos θ=(c+z)/(1+cz), c=cos θ₀, winds the compact azimuth
along the boundary. The stable cap is not the circle with renamed tension.
See Cagnazzo–Medina-Rincon–Zarembo 1712.07730, §2. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudeDisk
open WilsonDisk AdS4CFT3.AnnularRT

def q (c z : ℝ) := (c+z)/(1+c*z)
def k (c z : ℝ) := (1-c^2)/(1+c*z)^2

theorem q_der {c z : ℝ} (d : 1+c*z≠0) : HasDerivAt (q c) (k c z) z := by
  apply (((hasDerivAt_id' z).const_add c).div (((hasDerivAt_id' z).const_mul c).const_add 1) d).congr_deriv
  unfold k;ring
theorem round (c z : ℝ) (d : 1+c*z≠0) : 1-(q c z)^2=k c z*(1-z^2) := by
  unfold q k;field_simp;ring
theorem ads_metric {z : ℝ} (h : z∈Ioo (0:ℝ) 1) (θ : ℝ) :
    metric (body 1 z θ) (tangentZ 1 z θ) (tangentZ 1 z θ)=1/(z^2*(1-z^2)) ∧
    metric (body 1 z θ) (tangentAngle 1 z θ) (tangentAngle 1 z θ)=(1-z^2)/z^2 ∧
    metric (body 1 z θ) (tangentZ 1 z θ) (tangentAngle 1 z θ)=0 := by
  have P := hemi_pos h
  have Q : (hemisphereR 1 z)^2=1-z^2 := by simpa [hemisphereR] using (Real.sq_sqrt P.le)
  have Z : hemisphereR 1 z≠0 := (sqrt_pos.mpr P).ne'
  simp only [body,tangentZ,tangentAngle,tangent_dot,(hemisphereR_deriv h).deriv,mul_zero,mul_one,
    zero_add,add_zero,zero_div,one_mul, Q]
  constructor
  · field_simp [Z,h.1.ne',show 1-z^2≠0 by simpa using P.ne']
    ring_nf;rw [Q];ring
  · simp

/-- Round sphere ds²=dq²/(1−q²)+(1−q²)dφ²; at the north pole use the
continuous constant embedding, never an unconstrained coordinate q there. -/
def area (c z θ : ℝ) :=
  √((metric (body 1 z θ) (tangentZ 1 z θ) (tangentZ 1 z θ)+(deriv (q c) z)^2/(1-(q c z)^2))*
    (metric (body 1 z θ) (tangentAngle 1 z θ) (tangentAngle 1 z θ)+(1-(q c z)^2))-
    (metric (body 1 z θ) (tangentZ 1 z θ) (tangentAngle 1 z θ))^2)
theorem induced {c z : ℝ} (hc : c∈Icc (0:ℝ) 1) (hz : z∈Ioo (0:ℝ) 1) (θ : ℝ) :
    area c z θ=1/z^2+k c z := by
  have D : 0<1+c*z := by positivity [hc.1,hz.1]
  have C : 0≤1-c^2 := by nlinarith [mul_nonneg hc.1 (sub_nonneg.mpr hc.2)]
  have K : 0≤k c z := div_nonneg C (sq_nonneg _)
  have Z : 0<1-z^2 := by simpa using hemi_pos hz
  rw [area,(ads_metric hz θ).1,(ads_metric hz θ).2.1,(ads_metric hz θ).2.2,(q_der D.ne').deriv,round c z D.ne']
  simp only [zero_pow (by decide : 2≠0),sub_zero]
  rw [←Real.sqrt_sq (show 0≤1/z^2+k c z from by positivity)]
  congr 1
  rcases K.eq_or_lt with eq|pos
  · rw [←eq];field_simp [Z.ne',hz.1.ne'] <;> ring
  · field_simp [Z.ne',hz.1.ne',pos.ne'] <;> ring

def strip (c a b : ℝ) := ∫z in a..b,∫θ in (0:ℝ)..2*π,area c z θ
theorem cutoff {c a b : ℝ} (hc : c∈Icc (0:ℝ) 1) (a0 : 0<a) (ab : a≤b) (b1 : b≤1) :
    strip c a b=2*π*((1/a-1/b)+(q c b-q c a)) := by
  have E : strip c a b=2*π*∫z in a..b,(1/z^2+k c z) := by
    rw [strip,←intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_of_le ab,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo;intro z hz
    have Z : z∈Ioo (0:ℝ) 1:=⟨a0.trans hz.1,hz.2.trans_le b1⟩
    simp only [induced hc Z,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [E]
  let P := fun z : ℝ ↦ -1/z+q c z
  have D (z : ℝ) (hz : z∈uIcc a b) : HasDerivAt P (1/z^2+k c z) z := by
    rw [uIcc_of_le ab] at hz
    have H := a0.trans_le hz.1
    have A := (hasDerivAt_const z (-1:ℝ)).div (hasDerivAt_id' z) H.ne'
    apply (A.fun_add (q_der (show 1+c*z≠0 by positivity [hc.1]))).congr_deriv
    ring
  have I : IntervalIntegrable (fun z ↦1/z^2+k c z) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ab]
    apply ContinuousOn.add (f:=fun z : ℝ ↦1/z^2) (g:=fun z : ℝ ↦k c z)
    · apply continuousOn_const.div (continuous_id.continuousOn.pow 2)
      exact fun z hz ↦pow_ne_zero _ (a0.trans_le hz.1).ne'
    · change ContinuousOn (fun z : ℝ ↦ (1-c^2)/(1+c*z)^2) (Icc a b)
      exact continuousOn_const.div ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousOn
        (fun z hz ↦ pow_ne_zero 2 (show 1+c*z≠0 by have := a0.trans_le hz.1; positivity [hc.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D I];unfold P;ring

theorem cap {c z : ℝ} (hc : c∈Icc (0:ℝ) 1) (hz : z∈Ioc (0:ℝ) 1) :
    strip c z 1=2*π*(1/z-q c z) := by
  rw [cutoff hc hz.1 hz.2 le_rfl]
  have C := hc.1
  have D : 1+c ≠ 0 := by positivity
  have Q : q c 1=1 := by unfold q; simp only [mul_one];field_simp [D];ring
  rw [Q];ring

theorem uv {c : ℝ} (hc : c∈Icc (0:ℝ) 1) :
    Tendsto (fun z ↦strip c z 1-2*π/z) (𝓝[>] (0:ℝ)) (𝓝 (-2*π*c)) := by
  have T := ((q_der (c:=c) (z:=0) (by simp)).continuousAt.tendsto.const_mul (-2*π)).mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  simp only [q,mul_zero,add_zero,div_one] at T
  apply T.congr';filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with z h0 h1
  rw [cap hc ⟨h0,h1.le⟩,q];ring

#print axioms induced
#print axioms uv
end AdS5CFT4.Localization.LatitudeDisk


