import AdS5CFT4.Moduli.D3BlackThermal
import Mathlib.Analysis.Quaternion

/-! The global Euclidean Schwarzschild–AdS₅ lapse, its genuine bolt
regularity, and the *actual* angular area of the unit-quaternion S³. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global
open MeasureTheory Filter Set Metric Matrix
open scoped Interval Topology Quaternion BigOperators

abbrev QSpace := ℍ[ℝ]
local instance : MeasurableSpace QSpace := borel _
local instance : BorelSpace QSpace := ⟨rfl⟩
abbrev S3 := Metric.sphere (0:QSpace) 1
def area3 : Measure S3 := (volume : Measure QSpace).toSphere

theorem unit3_area : area3.real univ=2*Real.pi^2 := by
  have d : Module.finrank ℝ QSpace=4 := Quaternion.finrank_eq_four
  rw [area3,Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_even (show Module.finrank ℝ QSpace=2*2 from d) _ _,d]
  norm_num [Nat.factorial,ENNReal.toReal_ofReal (by positivity : 0≤Real.pi^2/2)]
  <;> ring

def F (L m u : ℝ) := 1+u^2/L^2-m/u^2
def mass (L H : ℝ) := H^2*(1+H^2/L^2)
def FD (L m u : ℝ) := 2*u/L^2+2*m/u^3
def FDD (L m u : ℝ) := 2/L^2-6*m/u^4

theorem dF (L m : ℝ) {u : ℝ} (hu : 0<u) : HasDerivAt (F L m) (FD L m u) u := by
  have h := (((((hasDerivAt_id u).pow 2).div_const (L^2)).const_add 1).sub
    ((hasDerivAt_const u m).div ((hasDerivAt_id u).pow 2) (by simpa using pow_ne_zero 2 hu.ne')))
  apply h.congr_deriv
  simp [Pi.pow_apply,FD]; field_simp; ring

theorem ddF (L m : ℝ) {u : ℝ} (hu : 0<u) : HasDerivAt (FD L m) (FDD L m u) u := by
  have h := ((((hasDerivAt_id u).const_mul 2).div_const (L^2)).add
    ((hasDerivAt_const u (2*m)).div ((hasDerivAt_id u).pow 3) (by simpa using pow_ne_zero 3 hu.ne')))
  apply h.congr_deriv
  simp [Pi.pow_apply,FDD]; field_simp; ring

theorem zeroF {L H : ℝ} (hL : 0<L) (hH : 0<H) : F L (mass L H) H=0 := by
  unfold F mass
  field_simp
  <;> ring

def boltR (H s : ℝ) := H+s^2
def boltQ (L H s : ℝ) := (boltR H s+H)*(1+((boltR H s)^2+H^2)/L^2)/(boltR H s)^2

theorem bolt_positive {L H : ℝ} (hL : 0<L) (hH : 0<H) (s : ℝ) : 0<boltQ L H s := by
  unfold boltQ boltR; positivity

theorem bolt_factor {L H : ℝ} (hL : 0<L) (hH : 0<H) (s : ℝ) :
    F L (mass L H) (boltR H s)=s^2*boltQ L H s := by
  have hb : 0<boltR H s := by unfold boltR; positivity
  unfold F mass boltQ
  field_simp [hb.ne',hL.ne']
  unfold boltR
  ring

theorem bolt_value {L H : ℝ} (hL : 0<L) (hH : 0<H) : boltQ L H 0=2/H+4*H/L^2 := by
  simp [boltQ,boltR]; field_simp; ring

def boltProper (L H s : ℝ) := ∫ t in (0:ℝ)..s,
  Real.sqrt ((2*t)^2/F L (mass L H) (boltR H t))

def boltCircle (L H β s : ℝ) := β*Real.sqrt (F L (mass L H) (boltR H s))

theorem actual_bolt_cone {L H : ℝ} (hL : 0<L) (hH : 0<H) (β : ℝ) :
    Tendsto (fun s ↦ boltCircle L H β s/boltProper L H s) (𝓝[>] 0)
      (𝓝 (β*(1/H+2*H/L^2))) := by
  have hn (s : ℝ) : (boltR H s)^2≠0 := by unfold boltR; positivity
  have q : Continuous (boltQ L H) := by unfold boltQ; apply Continuous.div _ _ hn <;> unfold boltR <;> fun_prop
  have p := bolt_positive hL hH
  have elem : Continuous (fun s ↦ 2/Real.sqrt (boltQ L H s)) :=
    continuous_const.div q.sqrt (fun s ↦ (Real.sqrt_pos.mpr (p s)).ne')
  have hd := (intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=0) (elem.intervalIntegrable _ _)
    elem.aestronglyMeasurable.stronglyMeasurableAtFilter elem.continuousAt).tendsto_slope_zero_right
  have hr : Tendsto (fun s ↦ boltProper L H s/s) (𝓝[>] 0) (𝓝 (2/Real.sqrt (boltQ L H 0))) := by
    apply hd.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0<s at hs
    have e : boltProper L H s=∫ t in (0:ℝ)..s, 2/Real.sqrt (boltQ L H t) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hs.le
      intro t ht
      dsimp only
      have hqt := p t
      rw [bolt_factor hL hH]
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [div_pow,Real.sq_sqrt (p t).le]
      field_simp [ht.1.ne',(p t).ne']
      <;> ring
    simp [e,div_eq_inv_mul]
  have hz : 2/Real.sqrt (boltQ L H 0)≠0 := by have := p 0; positivity
  have he := ((tendsto_const_nhds (x:=β)).mul
    ((q.sqrt.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)).tendsto).div hr hz
  have hl : β*Real.sqrt (boltQ L H 0)/(2/Real.sqrt (boltQ L H 0))=
      β*(1/H+2*H/L^2) := by
    rw [div_div_eq_mul_div, mul_assoc, ← sq,Real.sq_sqrt (p 0).le,bolt_value hL hH]
    ring
  rw [hl] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0<s at hs
  simp only [Pi.div_apply]
  rw [boltCircle,bolt_factor hL hH,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
  field_simp [hs.ne']
  <;> ring

def temperature (L H : ℝ) := (L^2+2*H^2)/(2*Real.pi*L^2*H)

theorem actual_period {L H : ℝ} (hL : 0<L) (hH : 0<H) (β : ℝ) :
    Tendsto (fun s ↦ boltCircle L H β s/boltProper L H s) (𝓝[>] 0) (𝓝 (2*Real.pi)) ↔
    β=(temperature L H)⁻¹ := by
  have hT : 0<L^2+2*H^2 := by positivity
  constructor
  · intro h
    have e := tendsto_nhds_unique (actual_bolt_cone hL hH β) h
    unfold temperature
    field_simp at e ⊢
    linear_combination e
  · rintro rfl
    convert actual_bolt_cone hL hH (temperature L H)⁻¹ using 2
    unfold temperature
    field_simp
    <;> ring

#print axioms unit3_area
#print axioms actual_period
end AdS5CFT4.Moduli.Global
