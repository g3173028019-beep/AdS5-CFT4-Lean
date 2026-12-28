import AdS5CFT4.Moduli.D3ShellWMass
import AdS5CFT4.Moduli.D3ShellPole

/-! The actual normalized uniform S5 pair probability for low bare W
mass, including its strict positive small-mass support and exact
fifth-power coefficient. This probes non-gauge-invariant off-diagonal
color rows at commuting Coulomb configurations, not the separately
gapped bulk singlet spectrum or an interacting gauge invariant state.
-/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell.Mass
open MeasureTheory Set Filter Real Metric AdS5CFT4.Moduli.Multi.Shell
open scoped ENNReal Interval Topology

def pairMassProb (v δ : ℝ) : ℝ :=
    (sphereMeasure.prod sphereMeasure).real
      {p : FiveSphere×FiveSphere | wMass v p.1 p.2≤cutoffMass v δ}/(π^3)^2

local instance : IsFiniteMeasure sphereMeasure := inferInstanceAs
  (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

/-- Both points are independently Haar distributed; the conditional
measure is independent of the first point, so genuine product measure
has exactly the same normalized cumulative probability. -/
theorem pair_mass_probability {v δ : ℝ} (vp:0<v)(d0:0<δ)(dpi:δ<π)
    (u:FiveSphere) : pairMassProb v δ=massProb v δ u := by
  let S : Set (FiveSphere×FiveSphere) := {p | cos δ ≤ inner ℝ p.1.val p.2.val}
  have E : {p : FiveSphere×FiveSphere|wMass v p.1 p.2≤cutoffMass v δ}=S :=
    Set.ext fun p ↦ threshold_iff vp d0.le dpi.le p.1 p.2
  have Sm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have H : (sphereMeasure.prod sphereMeasure) S=
      (area5*ENNReal.ofReal (∫ θ in (0:ℝ)..δ,sin θ^4))*sphereMeasure univ := by
    rw [Measure.prod_apply Sm]
    have J : (fun u:FiveSphere ↦ sphereMeasure (Prod.mk u ⁻¹' S)) =
        fun _ ↦ area5*ENNReal.ofReal (∫ θ in (0:ℝ)..δ,sin θ^4) := by
      funext p
      change sphereMeasure (coneSet δ p)=_
      exact cone_measure δ d0 dpi p
    rw [J,lintegral_const]
  unfold pairMassProb massProb
  rw [E,Measure.real_def,H,ENNReal.toReal_mul,ENNReal.toReal_mul]
  have A:(sphereMeasure univ).toReal=π^3:=fiveSphere_area
  rw [A,ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg d0.le (fun _ _ ↦ by positivity))]
  have C : {ω | wMass v u ω≤cutoffMass v δ}=coneSet δ u :=
    Set.ext fun ω ↦ threshold_iff vp d0.le dpi.le u ω
  rw [C,Measure.real_def,cone_measure δ d0 dpi u,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg d0.le (fun _ _ ↦ by positivity))]
  field_simp [Real.pi_ne_zero] <;>ring

/-- Actual sinc scaling of the compact angular measure density. -/
theorem scaled_angular_eq {δ:ℝ}(dp:0<δ):
    (∫ θ in (0:ℝ)..δ,sin θ^4)/δ^5 =
      ∫ t in (0:ℝ)..1,(sin (δ*t)/δ)^4 := by
  have H:=intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun x:ℝ ↦ sin x^4) dp.ne'
  simp only [mul_zero,mul_one,smul_eq_mul] at H
  change (∫ t in (0:ℝ)..1,sin (δ*t)^4)=_ at H
  have E : (fun t:ℝ ↦ (sin (δ*t)/δ)^4) =
      fun t ↦ (δ^4)⁻¹*sin (δ*t)^4 := by funext t;ring
  rw [E,intervalIntegral.integral_const_mul,H]
  ring

theorem sinc_scaled {t:ℝ}(tp:0<t):
    Tendsto (fun δ:ℝ ↦ sin (δ*t)/δ) (𝓝[>] 0) (𝓝 t) := by
  have H : Tendsto (fun δ:ℝ ↦ δ*t) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_id.mul_const t).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
    · filter_upwards [self_mem_nhdsWithin] with δ (dp:0<δ)
      exact (mul_pos dp tp).ne'
  have F:=((Real.tendsto_sin_div_nhdsNE_zero.comp H).const_mul t)
  simp only [mul_one] at F
  apply F.congr'
  filter_upwards [self_mem_nhdsWithin] with δ (dp:0<δ)
  change t*(sin (δ*t)/(δ*t))=sin (δ*t)/δ
  field_simp [dp.ne',tp.ne']

theorem angular_low_limit :
    Tendsto (fun δ ↦ (∫ θ in (0:ℝ)..δ,sin θ^4)/δ^5) (𝓝[>] 0) (𝓝 (1/5:ℝ)) := by
  have H := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioc (0:ℝ) 1)) (l:=𝓝[>] (0:ℝ))
    (F:=fun δ t:ℝ ↦ (sin (δ*t)/δ)^4) (f:=fun t:ℝ ↦ t^4)
    (fun _ ↦ (1:ℝ))
    (.of_forall fun δ ↦ (by fun_prop : Continuous (fun t:ℝ ↦ (sin (δ*t)/δ)^4)).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · have E : (∫ t:ℝ,t^4 ∂volume.restrict (Ioc (0:ℝ) 1))=1/5:=by
      rw [←intervalIntegral.integral_of_le zero_le_one,integral_pow]
      norm_num
    rw [E] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with δ (dp:0<δ)
    rw [scaled_angular_eq dp,intervalIntegral.integral_of_le zero_le_one]
  · filter_upwards [self_mem_nhdsWithin] with δ (dp:0<δ)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [norm_pow,Real.norm_eq_abs,abs_div,abs_of_pos dp]
    apply pow_le_one₀ (div_nonneg (abs_nonneg _) dp.le)
    apply (div_le_one dp).mpr
    calc
      _ ≤ |δ*t| := abs_sin_le_abs
      _ = δ*t := abs_of_nonneg (mul_nonneg dp.le ht.1.le)
      _ ≤ δ := by nlinarith [mul_nonneg dp.le (sub_nonneg.mpr ht.2)]
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact (sinc_scaled ht.1).pow 4

theorem cutoff_mass_slope (v:ℝ) :
    Tendsto (fun δ ↦ cutoffMass v δ/δ) (𝓝[>] 0) (𝓝 v) := by
  have H:= (sinc_scaled (by norm_num:0<(1/2:ℝ))).const_mul (2*v)
  have E:(2*v)*(1/2:ℝ)=v:=by ring
  rw [E] at H
  apply H.congr'
  filter_upwards [] with δ
  unfold cutoffMass
  ring

/-- Exact physical mass scaling, not just a small polar angle. -/
theorem low_bare_mass_coefficient {v:ℝ}(vp:0<v)(u:FiveSphere):
    Tendsto (fun δ ↦ massProb v δ u/(cutoffMass v δ)^5) (𝓝[>] 0)
      (𝓝 (8/(15*π*v^5))) := by
  have H:=((angular_low_limit.const_mul (8/(3*π))).div ((cutoff_mass_slope v).pow 5)
    (pow_ne_zero 5 vp.ne'))
  have E:(8/(3*π))*(1/5)/(v^5)=8/(15*π*v^5):=by ring
  rw [E] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with δ ht
  rw [angular_mass_probability vp ht.1 ht.2]
  change (8/(3*π))*((∫ θ in (0:ℝ)..δ,sin θ^4)/δ^5)/(cutoffMass v δ/δ)^5=_
  have P : 0<cutoffMass v δ := by
    unfold cutoffMass
    exact mul_pos (by positivity)
      (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2,Real.pi_pos]))
  field_simp [ht.1.ne',P.ne'] <;>ring

theorem low_pair_mass_coefficient {v:ℝ}(vp:0<v)(u:FiveSphere):
    Tendsto (fun δ ↦ pairMassProb v δ/(cutoffMass v δ)^5) (𝓝[>] 0)
      (𝓝 (8/(15*π*v^5))) := by
  apply (low_bare_mass_coefficient vp u).congr'
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with δ ht
  rw [pair_mass_probability vp ht.1 ht.2 u]

theorem positive_cutoff_prob {v δ:ℝ}(vp:0<v)(dp:0<δ)(dpi:δ<π)(u:FiveSphere):
    0<massProb v δ u := by
  rw [angular_mass_probability vp dp dpi]
  apply mul_pos (by positivity)
  apply intervalIntegral.integral_pos dp (continuous_sin.pow 4).continuousOn
  · intro t _;change 0≤sin t^4;positivity
  · have hp:0<δ/2:=by positivity
    exact ⟨δ/2,⟨hp.le,by linarith⟩,
      pow_pos (sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])) _⟩

/-- In the continuous angular population, bare off-diagonal masses
can be strictly positive and arbitrarily small; duplicates at the
same point have zero original sphere measure and do not explain this. -/
theorem arbitrarily_small_bare_W {v E:ℝ}(vp:0<v)(Ep:0<E)(u:FiveSphere):
    ∃ ω:FiveSphere,0<wMass v u ω ∧ wMass v u ω≤E := by
  let δ:=min (π/2) (E/v)
  have dp:0<δ:=lt_min (by positivity) (div_pos Ep vp)
  have dpi:δ<π:=(min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  have C:cutoffMass v δ≤E:=by
    unfold cutoffMass
    calc
      _≤2*v*(δ/2):=mul_le_mul_of_nonneg_left (sin_le (by positivity:0≤δ/2)) (by positivity)
      _=v*δ:=by ring
      _≤v*(E/v):=mul_le_mul_of_nonneg_left (min_le_right _ _) vp.le
      _=E:=by field_simp [vp.ne']
  have P:=positive_cutoff_prob vp dp dpi u
  by_contra Hno
  let S:Set FiveSphere:={ω|wMass v u ω≤cutoffMass v δ}
  have sub:S⊆{u}:=by
    intro ω hw
    have M:wMass v u ω≤E:=hw.trans C
    by_contra distinct
    have Z:wMass v u ω=0:=
      le_antisymm (le_of_not_gt fun h ↦ Hno ⟨ω,h,M⟩) (by unfold wMass;positivity)
    rw [actual_wMass,←smul_sub,norm_eq_zero] at Z
    have J:ω.val-u.val=0:=(smul_eq_zero.mp Z).resolve_left vp.ne'
    exact distinct (mem_singleton_iff.mpr (Subtype.ext (sub_eq_zero.mp J)))
  have Z:sphereMeasure S=0:=le_antisymm ((measure_mono sub).trans_eq (shell_pole_null u)) bot_le
  have Q:massProb v δ u=0:=by
    unfold massProb
    change (sphereMeasure S).toReal/π^3=0
    simp [Z]
  exact P.ne' Q

#print axioms pair_mass_probability
#print axioms angular_low_limit
#print axioms low_pair_mass_coefficient
#print axioms arbitrarily_small_bare_W
end AdS5CFT4.Moduli.Multi.Shell.Mass
