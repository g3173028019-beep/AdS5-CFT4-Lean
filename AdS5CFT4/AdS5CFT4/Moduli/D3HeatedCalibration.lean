import AdS5CFT4.Moduli.D3BallGraphMinimum

/-! First-order thermal calibration in the spatial Schwarzschild–AdS₅
metric. The new primitive is r⁵/(10√(r²+z²)); exact cancellation in its
dual norm leaves a uniformly quadratic defect on compact positive slabs. -/
noncomputable section
namespace AdS5CFT4.Moduli.HeatBall
open MeasureTheory Set Filter
open scoped Interval Topology

def S (r z : ℝ) := Real.sqrt (r^2+z^2)
def W (r z : ℝ) := r^2/z^3
def A (r z : ℝ) := z/S r z
def B (r z : ℝ) := -r/S r z
def A1 (r z : ℝ) := r^2*z^3*(5*(S r z)^2-r^2)/(10*(S r z)^3)
def B1 (r z : ℝ) := -r^3*z^4/(10*(S r z)^3)
def P1 (r z : ℝ) := r^5/(10*S r z)
def heatDensity (μ r z d : ℝ) := W r z * Real.sqrt (1+d^2/(1-μ*z^4))

theorem Spos (r : ℝ) {z : ℝ} (hz : 0<z) : 0<S r z := by unfold S; positivity
theorem Ssq (r z : ℝ) : (S r z)^2=r^2+z^2 := Real.sq_sqrt (by positivity)

theorem dual_cancel (r : ℝ) {z : ℝ} (hz : 0<z) :
    (A r z)^2+(B r z)^2=1 ∧
    2*(A r z*A1 r z+B r z*B1 r z)=z^4*(B r z)^2 := by
  have hs := (Spos r hz).ne'
  constructor
  · unfold A B
    field_simp [hs]
    linear_combination -(Ssq r z)
  · unfold A B A1 B1
    field_simp [hs]
    ring

theorem slopeS {z : ℝ→ℝ} {r d : ℝ} (hz : 0<z r) (hd : HasDerivAt z d r) :
    HasDerivAt (fun t ↦ S t (z t)) ((r+z r*d)/S r (z r)) r := by
  have h := (((hasDerivAt_id r).pow 2).add (hd.pow 2)).sqrt
    (by change r^2+(z r)^2≠0; positivity)
  apply h.congr_deriv
  unfold S
  simp [Pi.add_apply,Pi.pow_apply]
  ring

theorem P1_graph_derivative {z : ℝ→ℝ} {r d : ℝ} (hz : 0<z r) (hd : HasDerivAt z d r) :
    HasDerivAt (fun t ↦ P1 t (z t)) (W r (z r)*(A1 r (z r)+B1 r (z r)*d)) r := by
  have hs := Spos r hz
  have h := ((hasDerivAt_id r).pow 5).div ((slopeS hz hd).const_mul 10) (by positivity)
  apply h.congr_deriv
  unfold W A1 B1
  simp [Pi.pow_apply]
  field_simp [hs.ne',hz.ne']
  ring

theorem cal0_normalized (r d : ℝ) {z : ℝ} (hz : 0<z) :
    calibrationDensity r z d = W r z*(A r z+B r z*d) := by
  have hs := Spos r hz
  have e : Real.sqrt (1+(r/z)^2) = S r z/z := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    simp only [div_pow,Ssq]
    field_simp
    <;> ring
  rw [calibrationDensity,e]
  unfold A B W
  field_simp
  <;> ring

def errCoeff (r z : ℝ) :=
  (A1 r z)^2+(B1 r z)^2+2*z^4*|B r z*B1 r z|

theorem compact_error_bound (b δ M : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Icc 0 b, ∀ z∈Icc δ M, errCoeff r z ≤ C := by
  let box : Set (ℝ×ℝ) := Icc 0 b ×ˢ Icc δ M
  have sc : Continuous (fun p : ℝ×ℝ ↦ S p.1 p.2) := by unfold S; fun_prop
  have nz : ∀ x∈box, S x.1 x.2 ≠ 0 := fun x hx ↦ (Spos _ (hδ.trans_le hx.2.1)).ne'
  have nz3 : ∀ x∈box, 10*(S x.1 x.2)^3 ≠ 0 := fun x hx ↦ mul_ne_zero (by norm_num)
    (pow_ne_zero _ (nz x hx))
  have r0 : ContinuousOn (fun x : ℝ×ℝ ↦ x.1) box := continuous_fst.continuousOn
  have z0 : ContinuousOn (fun x : ℝ×ℝ ↦ x.2) box := continuous_snd.continuousOn
  have ss := sc.continuousOn (s:=box)
  have den := continuousOn_const (c:=(10:ℝ)) |>.mul (ss.pow 3)
  have ac : ContinuousOn (fun x : ℝ×ℝ ↦ A1 x.1 x.2) box := by
    unfold A1
    exact (((r0.pow 2).mul (z0.pow 3)).mul ((continuousOn_const.mul (ss.pow 2)).sub (r0.pow 2))).div den nz3
  have bc : ContinuousOn (fun x : ℝ×ℝ ↦ B1 x.1 x.2) box := by
    unfold B1
    exact (((r0.pow 3).neg).mul (z0.pow 4)).div den nz3
  have b0 : ContinuousOn (fun x : ℝ×ℝ ↦ B x.1 x.2) box := by
    unfold B
    exact r0.neg.div ss nz
  have hc : ContinuousOn (fun x : ℝ×ℝ ↦ errCoeff x.1 x.2) box := by
    unfold errCoeff
    exact ((ac.pow 2).add (bc.pow 2)).add
      ((continuousOn_const.mul (continuous_snd.continuousOn.pow 4)).mul ((b0.mul bc).abs))
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc
  exact ⟨max 0 C,le_max_left ..,fun r hr z hz ↦
    (hC (mem_image_of_mem _ (show (r,z)∈box from ⟨hr,hz⟩))).trans (le_max_right ..)⟩

theorem dual_error {μ z C : ℝ} (r : ℝ) (hz : 0<z) (hμ : 0≤μ) (hc : errCoeff r z ≤ C) :
    (A r z + μ*A1 r z)^2+(1-μ*z^4)*(B r z + μ*B1 r z)^2 ≤ 1+C*μ^2 := by
  obtain ⟨h0,h1⟩ := dual_cancel r hz
  have hb : -2*z^4*(B r z*B1 r z) ≤ 2*z^4*|B r z*B1 r z| := by
    have hh := mul_le_mul_of_nonneg_left (neg_le_abs (B r z*B1 r z)) (by positivity : 0≤2*z^4)
    linarith only [hh]
  have e : (A r z + μ*A1 r z)^2+(1-μ*z^4)*(B r z + μ*B1 r z)^2 =
      1+μ^2*((A1 r z)^2+(B1 r z)^2-2*z^4*(B r z*B1 r z)-μ*z^4*(B1 r z)^2) := by
    linear_combination h0 + μ*h1
  rw [e]
  have hK : (A1 r z)^2+(B1 r z)^2-2*z^4*(B r z*B1 r z)-μ*z^4*(B1 r z)^2 ≤ C := by
    unfold errCoeff at hc
    linarith only [hb,hc,mul_nonneg (mul_nonneg hμ (pow_nonneg hz.le 4)) (sq_nonneg (B1 r z))]
  linarith only [mul_le_mul_of_nonneg_left hK (sq_nonneg μ)]

theorem covector_bound {e d a b c : ℝ} (he : 0<e) (hc : 1≤c)
    (hn : a^2+e*b^2 ≤ c) :
    a+b*d ≤ c*Real.sqrt (1+d^2/e) := by
  have hp : 0≤1+d^2/e := by positivity
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt hp]
  calc
    (a+b*d)^2 ≤ (a^2+e*b^2)*(1+d^2/e) := by
      have h : 0 ≤ (a*d-e*b)^2/e := by positivity
      field_simp [he.ne'] at h ⊢
      nlinarith only [sq_nonneg (a*d-e*b)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hn.trans (by nlinarith only [hc,mul_nonneg (by linarith : 0≤c) (sub_nonneg.mpr hc)])) hp

theorem heat_calibration {μ z C : ℝ} (r d : ℝ) (hz : 0<z) (hμ : 0≤μ) (hC : 0≤C)
    (hblack : 0<1-μ*z^4) (herr : errCoeff r z ≤ C) :
    calibrationDensity r z d + μ*(W r z*(A1 r z+B1 r z*d)) ≤ (1+C*μ^2)*heatDensity μ r z d := by
  have hb := covector_bound (d:=d) hblack (le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg μ)))
    (dual_error r hz hμ herr)
  have w : 0≤W r z := by unfold W; positivity
  rw [cal0_normalized _ _ hz,heatDensity]
  linarith only [mul_le_mul_of_nonneg_left hb w]

#print axioms heat_calibration
end AdS5CFT4.Moduli.HeatBall
