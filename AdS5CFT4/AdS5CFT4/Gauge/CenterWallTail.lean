import AdS5CFT4.Gauge.CenterWallFourier
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual analytic half-wall, with a coordinate x increasing from the
center towards the vacuum. Its reflection gives a complete heteroclinic.
No unrelated path of Cartan eigenvalues is assumed to minimize. -/
noncomputable section
namespace AdS5CFT4.Gauge.CenterWall
open Real Set Filter
open scoped Topology

def w0 : ℝ := 2-sqrt 3
def w (c x:ℝ) : ℝ := w0*exp (-(sqrt (3/2)*c*x))
def tail (c x:ℝ) : ℝ := 3*w c x/(1+w c x)^2
def slope (q:ℝ) : ℝ := sqrt (3/2-2*q)

theorem w0_bounds : 0<w0 ∧ w0<1 := by
  have s:=sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have h:=sqrt_nonneg 3
  unfold w0
  constructor <;> nlinarith

theorem w_bounds {c x:ℝ} (hc:0<c) (hx:0≤x) : 0<w c x ∧ w c x≤w0 := by
  unfold w
  refine ⟨mul_pos w0_bounds.1 (exp_pos _),?_⟩
  have E:exp (-(sqrt (3/2)*c*x))≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  simpa using mul_le_mul_of_nonneg_left E w0_bounds.1.le

theorem w_lt_one {c x:ℝ} (hc:0<c) (hx:0≤x) : w c x<1 :=
  (w_bounds hc hx).2.trans_lt w0_bounds.2

theorem tail_center (c:ℝ) : tail c 0=1/2 := by
  unfold tail w w0
  simp
  have h:=sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hs:=sqrt_nonneg 3
  have hne:3-sqrt 3≠0:=by nlinarith
  rw [show 1+(2-sqrt 3)=3-sqrt 3 by ring]
  field_simp [hne]
  nlinarith

theorem w_deriv (c x:ℝ) :
    HasDerivAt (w c) (-(sqrt (3/2)*c)*w c x) x := by
  unfold w
  have d:=((hasDerivAt_id x).const_mul (-(sqrt (3/2)*c))).exp.const_mul w0
  convert d using 1 <;> simp [id] <;> ring

theorem tail_deriv (c x:ℝ) (h:1+w c x≠0) :
    HasDerivAt (tail c) (-(sqrt (3/2)*c)*3*w c x*(1-w c x)/(1+w c x)^3) x := by
  have d:=w_deriv c x
  have D: (1+w c x)^2≠0:=pow_ne_zero _ h
  have a:= (d.const_mul 3).div ((d.const_add 1).pow 2) D
  convert a using 1
  · rfl
  · simp only [Pi.pow_apply,Nat.cast_ofNat]
    norm_num
    field_simp [h]
    ring

theorem tail_slope {c x:ℝ} (hc:0<c) (hx:0≤x) :
    slope (tail c x)=sqrt (3/2)*(1-w c x)/(1+w c x) := by
  have hw:=w_bounds hc hx
  have hu:=w_lt_one hc hx
  have hne:1+w c x≠0:=by linarith
  have G:3/2-2*tail c x=(sqrt (3/2)*(1-w c x)/(1+w c x))^2:=by
    unfold tail
    rw [div_pow,mul_pow,sq_sqrt (show (0:ℝ)≤3/2 by norm_num)]
    field_simp
    ring
  rw [slope,G,sqrt_sq]
  exact div_nonneg (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr hu.le)) (by linarith [hw.1])

theorem actual_first_order {c x:ℝ} (hc:0<c) (hx:0≤x) :
    HasDerivAt (tail c) (-c*tail c x*slope (tail c x)) x := by
  have hw:=w_bounds hc hx
  have hne:1+w c x≠0:=by linarith
  convert tail_deriv c x hne using 1
  rw [tail_slope hc hx,tail]
  field_simp [hne]

theorem tail_positive {c x:ℝ} (hc:0<c) (hx:0≤x) : 0<tail c x := by
  unfold tail
  have :=(w_bounds hc hx).1
  positivity

theorem tail_decreasing {c:ℝ} (hc:0<c) : StrictAntiOn (tail c) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (0:ℝ))
  · intro x hx
    exact (actual_first_order hc hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(actual_first_order hc hx.le).deriv,tail_slope hc hx.le]
    have h1:=tail_positive hc hx.le
    have h2:0<1-w c x:=sub_pos.mpr (w_lt_one hc hx.le)
    have h3:0<1+w c x:=by linarith [(w_bounds hc hx.le).1]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) h1) (by positivity)

theorem tail_range {c x:ℝ} (hc:0<c) (hx:0≤x) :
    tail c x ∈ Ioc (0:ℝ) (1/2) := by
  refine ⟨tail_positive hc hx,?_⟩
  rw [←tail_center c]
  exact (tail_decreasing hc).antitoneOn (by simp) hx hx

theorem tail_vacuum {c:ℝ} (hc:0<c) : Tendsto (tail c) atTop (𝓝 0) := by
  have H:=Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (neg_neg_of_pos (mul_pos (sqrt_pos.2 (by norm_num : (0:ℝ)<3/2)) hc)))
  have W : Tendsto (w c) atTop (𝓝 0) := by
    have a:=H.const_mul w0
    change Tendsto (fun x=>w0*exp (-(sqrt (3/2)*c*x))) atTop (𝓝 0)
    simpa only [mul_zero,neg_mul,id_eq,Function.comp_apply] using a
  have Z: Tendsto (fun x=>3*w c x/(1+w c x)^2) atTop (𝓝 (3*0/(1+0)^2)) :=
    (W.const_mul 3).div ((W.const_add 1).pow 2) (by norm_num)
  change Tendsto (fun x=>3*w c x/(1+w c x)^2) atTop (𝓝 0)
  simpa using Z

#print axioms actual_first_order
#print axioms tail_range
#print axioms tail_vacuum
end AdS5CFT4.Gauge.CenterWall
