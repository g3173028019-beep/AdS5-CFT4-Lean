import AdS5CFT4.Localization.LatitudeDisk
/-! # A calibration within the axially symmetric internal profile class
Keep the AdS hemisphere fixed, but allow every C¹ radial latitude on the
round internal S² (not merely monotone profiles). The nonnegative square
fixes the first-order saturation equation. This is not a global theorem
for arbitrary string immersions or for the coupled quantum path integral. -/
open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudeCalibration
open LatitudeDisk
def determinant (z g v : ℝ) := (1/(z^2*(1-z^2))+v^2/(1-g^2))*((1-z^2)/z^2+(1-g^2))
theorem defect {z g : ℝ} (hz : z∈Ioo (0:ℝ) 1) (hg : |g|<1) (v : ℝ) :
    determinant z g v-(1/z^2+v)^2=((1-g^2)-v*(1-z^2))^2/(z^2*(1-z^2)*(1-g^2)) := by
  have Z : 0<1-z^2 := by nlinarith [mul_pos (sub_pos.mpr hz.2) (by linarith [hz.1] : 0<1+z)]
  have G : 0<1-g^2 := by have G:=abs_lt.mp hg;nlinarith [mul_pos (show 0<1+g by linarith only [G.1]) (show 0<1-g by linarith only [G.2])]
  unfold determinant;field_simp [hz.1.ne',Z.ne',G.ne'];ring
theorem calibrated {z g : ℝ} (hz : z∈Ioo (0:ℝ) 1) (hg : |g|<1) (v : ℝ) :
    1/z^2+v ≤ √(determinant z g v) := by
  have D:=defect hz hg v
  have Z : 0<1-z^2 := by nlinarith [mul_pos (sub_pos.mpr hz.2) (by linarith [hz.1] : 0<1+z)]
  have G : 0<1-g^2 := by have G:=abs_lt.mp hg;nlinarith [mul_pos (show 0<1+g by linarith only [G.1]) (show 0<1-g by linarith only [G.2])]
  have H : (1/z^2+v)^2≤determinant z g v := by linarith only [D,show 0≤((1-g^2)-v*(1-z^2))^2/(z^2*(1-z^2)*(1-g^2)) by positivity]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt H))
def accessibleArea (g dg : ℝ → ℝ) (a b : ℝ) := 2*π*∫z in a..b,√(determinant z (g z) (dg z))
theorem lower {g dg : ℝ → ℝ} {a b : ℝ} (a0 : 0<a) (ab : a≤b) (b1 : b<1)
    (d : ∀ z∈Icc a b, HasDerivAt g (dg z) z) (v : ContinuousOn dg (Icc a b))
    (range : ∀z∈Icc a b,|g z|<1) :
    2*π*((1/a-1/b)+(g b-g a))≤accessibleArea g dg a b := by
  have derivP (z : ℝ) (h : z∈uIcc a b) : HasDerivAt (fun t ↦-1/t+g t) (1/z^2+dg z) z := by
    rw [uIcc_of_le ab] at h
    have e := ((hasDerivAt_const z (-1:ℝ)).div (hasDerivAt_id' z) (a0.trans_le h.1).ne').add (d z h)
    apply e.congr_deriv;ring
  have Z (z : ℝ) (h : z∈Icc a b) : z∈Ioo (0:ℝ) 1 := ⟨a0.trans_le h.1,h.2.trans_lt b1⟩
  have GC : ContinuousOn g (Icc a b) := continuousOn_of_forall_continuousAt (fun z h ↦(d z h).continuousAt)
  have C : ContinuousOn (fun z ↦1/z^2+dg z) (Icc a b) :=
    (continuousOn_const.div (continuous_id.pow 2).continuousOn (fun z h ↦pow_ne_zero _ (Z z h).1.ne')).add v
  have AC : ContinuousOn (fun z ↦√(determinant z (g z) (dg z))) (Icc a b) := by
    have X : ContinuousOn (fun z : ℝ ↦ z^2) (Icc a b) := (continuous_id.pow 2).continuousOn
    have Y : ContinuousOn (fun z : ℝ ↦ 1-z^2) (Icc a b) := continuousOn_const.sub X
    have G : ContinuousOn (fun z ↦ 1-(g z)^2) (Icc a b) := continuousOn_const.sub (GC.pow 2)
    have x0 (z : ℝ) (hz : z∈Icc a b) : z^2≠0 := pow_ne_zero 2 (Z z hz).1.ne'
    have y0 (z : ℝ) (hz : z∈Icc a b) : 1-z^2≠0 := by
      have h0:=(Z z hz).1;have h1:=(Z z hz).2
      nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0<1+z)]
    have g0 (z : ℝ) (hz : z∈Icc a b) : 1-(g z)^2≠0 := by
      have H:=abs_lt.mp (range z hz)
      nlinarith [mul_pos (by linarith only [H.1] : 0<1+g z) (by linarith only [H.2] : 0<1-g z)]
    have M : ContinuousOn (fun z : ℝ ↦1/(z^2*(1-z^2))) (Icc a b) :=
      continuousOn_const.div (X.mul Y) (fun z hz ↦mul_ne_zero (x0 z hz) (y0 z hz))
    exact ((M.add ((v.pow 2).div G g0)).mul ((Y.div X x0).add G)).sqrt
  rw [←uIcc_of_le ab] at C AC
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt derivP C.intervalIntegrable
  unfold accessibleArea;gcongr
  calc _ = ∫ z in a..b,(1/z^2+dg z) := by rw [E];ring
       _ ≤ _ := intervalIntegral.integral_mono_on ab C.intervalIntegrable AC.intervalIntegrable (fun z h ↦calibrated (Z z h) (range z h) (dg z))
theorem actual_min {c a b : ℝ} (hc : c∈Icc (0:ℝ) 1) (a0 : 0<a) (ab : a≤b) (b1 : b<1)
    {g dg : ℝ → ℝ} (d : ∀z∈Icc a b,HasDerivAt g (dg z) z) (v : ContinuousOn dg (Icc a b))
    (r : ∀z∈Icc a b,|g z|<1) (L : g a=q c a) (R : g b=q c b) :
    strip c a b ≤ accessibleArea g dg a b := by
  rw [cutoff hc a0 ab b1.le,←L,←R];exact lower a0 ab b1 d v r
#print axioms actual_min
end AdS5CFT4.Localization.LatitudeCalibration


