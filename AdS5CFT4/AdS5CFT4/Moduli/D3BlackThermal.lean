import AdS5CFT4.Moduli.D3BlackEinstein

/-! Hawking temperature from the circumference/proper-radius ratio of
the actual Euclidean time circles; Bekenstein–Hawking entropy from the
three-direction induced horizon determinant. -/
noncomputable section
namespace AdS5CFT4.Moduli.Black
open Matrix MeasureTheory Set Filter
open scoped Interval Topology

theorem static_coordinate_pair {f : ℝ} (hf : f≠0) (dt dr et er : ℝ) :
    -f*(dt+dr/f)*(et+er/f)+(dt+dr/f)*er+dr*(et+er/f) =
      -f*dt*et+dr*er/f := by field_simp; ring

def tipR (L H s : ℝ) := H+(H/L^2)*s^2
def tipQ (L H s : ℝ) := (H/L^2)*(tipR L H s+H)*((tipR L H s)^2+H^2)/
  ((tipR L H s)^2*L^2)

theorem tipR_pos {L H : ℝ} (hL : 0<L) (hH : 0<H) (s : ℝ) : 0<tipR L H s := by
  unfold tipR
  positivity

theorem tipQ_pos {L H : ℝ} (hL : 0<L) (hH : 0<H) (s : ℝ) : 0<tipQ L H s := by
  have hr := tipR_pos hL hH s
  unfold tipQ
  positivity

theorem Qzero {L H : ℝ} (hL : 0<L) (hH : 0<H) :
    tipQ L H 0 = (2*H/L^2)^2 := by
  simp [tipQ,tipR]
  field_simp
  <;> ring

theorem tip_lapse {L H : ℝ} (hL : 0<L) (hH : 0<H) (s : ℝ) :
    lapse L H (tipR L H s) = s^2*tipQ L H s := by
  have hr := (tipR_pos hL hH s).ne'
  unfold lapse tipQ
  field_simp [hr,hL.ne']
  unfold tipR
  field_simp [hL.ne']
  ring

theorem tipR_derivative (L H s : ℝ) : HasDerivAt (tipR L H) (2*(H/L^2)*s) s := by
  have h := (((hasDerivAt_id s).pow 2).const_mul (H/L^2)).const_add H
  apply h.congr_deriv
  simp
  ring

def radialElement (L H s : ℝ) := Real.sqrt ((deriv (tipR L H) s)^2/lapse L H (tipR L H s))
def properRadius (L H s : ℝ) := ∫ t in (0:ℝ)..s, radialElement L H t

def tipA (L H s : ℝ) := Real.sqrt ((2*H/L^2)^2/tipQ L H s)

theorem radial_measure_regular {L H s : ℝ} (hL : 0<L) (hH : 0<H) (hs : s≠0) :
    radialElement L H s = tipA L H s := by
  rw [radialElement,(tipR_derivative L H s).deriv,tip_lapse hL hH,tipA]
  congr 1
  field_simp [hs,(tipQ_pos hL hH s).ne']
  <;> ring

theorem tipA_cont {L H : ℝ} (hL : 0<L) (hH : 0<H) : Continuous (tipA L H) := by
  have hr : ∀ s : ℝ, (tipR L H s)^2*L^2 ≠ 0 := fun s ↦ by have := tipR_pos hL hH s; positivity
  have hq : Continuous (tipQ L H) := by
    unfold tipQ
    apply Continuous.div _ _ hr <;> unfold tipR <;> fun_prop
  exact (continuous_const.div hq (fun s ↦ (tipQ_pos hL hH s).ne')).sqrt

theorem properRadius_tangent {L H : ℝ} (hL : 0<L) (hH : 0<H) :
    Tendsto (fun s ↦ properRadius L H s/s) (𝓝[>] 0) (𝓝 1) := by
  have hc := tipA_cont hL hH
  have h := (intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=0) (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).tendsto_slope_zero_right
  have eq0 : tipA L H 0 = 1 := by simp [tipA,Qzero hL hH,hL.ne',hH.ne']
  rw [eq0] at h
  simp only [zero_add,intervalIntegral.integral_same,sub_zero,smul_eq_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have eq : properRadius L H s = ∫ t in (0:ℝ)..s, tipA L H t :=
    intervalIntegral.integral_congr_Ioo_of_le hs.le (fun t ht ↦ radial_measure_regular hL hH ht.1.ne')
  rw [eq]; ring

def circumference (L H β s : ℝ) := β * Real.sqrt (lapse L H (tipR L H s))

theorem circle_ratio {L H : ℝ} (hL : 0<L) (hH : 0<H) (β : ℝ) :
    Tendsto (fun s ↦ circumference L H β s/properRadius L H s) (𝓝[>] 0)
      (𝓝 (β*(2*H/L^2))) := by
  have hr : ∀ s : ℝ, (tipR L H s)^2*L^2 ≠ 0 := fun s ↦ by have := tipR_pos hL hH s; positivity
  have hq : Continuous (tipQ L H) := by
    unfold tipQ
    apply Continuous.div _ _ hr <;> unfold tipR <;> fun_prop
  have h := (tendsto_const_nhds (x:=β)).mul
    ((hq.sqrt.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)).tendsto
  rw [Qzero hL hH, Real.sqrt_sq (by positivity)] at h
  have ht := h.div (properRadius_tangent hL hH) one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0<s at hs
  simp only [Pi.div_apply]
  rw [circumference,tip_lapse hL hH,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
  field_simp [hs.ne']
  <;> ring

/-- No conical singularity means the circumference/proper-radius limit
is 2π; the positive thermodynamic period is *determined* by the metric. -/
theorem no_cone_iff_period {L H : ℝ} (hL : 0<L) (hH : 0<H) (β : ℝ) :
    Tendsto (fun s ↦ circumference L H β s/properRadius L H s) (𝓝[>] 0) (𝓝 (2*Real.pi)) ↔
    β = Real.pi*L^2/H := by
  constructor
  · intro h
    have e := tendsto_nhds_unique (circle_ratio hL hH β) h
    field_simp at e ⊢
    linear_combination e
  · rintro rfl
    convert circle_ratio hL hH (Real.pi*L^2/H) using 2
    field_simp

def hawkingT (L H : ℝ) := H/(Real.pi*L^2)
def horizonEntropy (L H G5 : ℝ) :=
  Real.sqrt (((H^2/L^2) • (1:Matrix (Fin 3) (Fin 3) ℝ)).det)/(4*G5)

theorem horizon_entropy_exact {L H : ℝ} (hL : 0<L) (hH : 0<H) (G5 : ℝ) :
    horizonEntropy L H G5 = (H/L)^3/(4*G5) := by
  rw [horizonEntropy,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one]
  congr 1
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  ring

/-- Horizon area density with the independently quantized five-form,
zero-mode reduction and standard IIB Newton normalization. -/
theorem D3_horizon_entropy {gs α L G10 G5 H r : ℝ} (hg : 0<gs) (hα : 0<α)
    (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) (hH : 0<H) (hr : 0<r) (N : ℕ)
    (quantized : magneticFiveFlux gs 1 (L^4) r = (2*Real.pi)^4*α^2*N)
    (iib : 16*Real.pi*G10 = (2*Real.pi)^7*gs^2*α^4)
    (reduced : EHZeroModeMatches L G10 G5) :
    horizonEntropy L H G5 = (Real.pi^2/2)*(N:ℝ)^2*(hawkingT L H)^3 := by
  have ch := D3_five_newton_factor hg hα hL h10 h5 hr N quantized iib reduced
  rw [horizon_entropy_exact hL hH]
  unfold hawkingT
  field_simp at ch ⊢
  linear_combination ch/2

#print axioms no_cone_iff_period
#print axioms D3_horizon_entropy
end AdS5CFT4.Moduli.Black
