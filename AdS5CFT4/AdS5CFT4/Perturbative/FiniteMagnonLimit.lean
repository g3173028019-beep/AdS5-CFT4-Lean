import AdS5CFT4.Perturbative.FiniteMagnonCharges
import AdS5CFT4.Perturbative.SpinContinuumGrid
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Controlled infinite-size endpoint of the genuine finite-size orbit.
At fixed 0<v<1 choose ω=1+1/(n+1)→1. The moving turning-point denominator
never causes a hidden divergent integral: both finite charge integrands admit
uniform bounds, with the dangerous center correction bounded by √a. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnon
open Real Filter Set MeasureTheory
open scoped Topology
set_option linter.unusedSimpArgs false

def family (v : ℝ) (V : 0<v) (W : v<1) (n:ℕ) : Params :=
  ⟨v,1+LongWave.dx n,V,W,by linarith [LongWave.dx_pos n]⟩

variable {v : ℝ} (V:0<v) (W:v<1)
local notation "P" => family v V W

theorem omega_limit : Tendsto (fun n=>(P n).w) atTop (𝓝 1):=by
  simpa [family] using LongWave.dx_limit.const_add 1
theorem omega_le_two (n : ℕ) : (P n).w≤2:=by
  unfold family LongWave.dx
  dsimp
  have h:(1:ℝ)/((n:ℝ)+1)≤1:=(div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ)≤(n:ℝ)+1)
  linarith

def s (v : ℝ) := Real.sqrt (1-v^2)
def zlim (v q : ℝ) := s v*|cos q|
def momlim (v q : ℝ) := v*zlim v q/(1-zlim v q^2)
include V W
theorem cpos : 0<1-v^2:=by nlinarith [mul_pos V (sub_pos.mpr W)]
theorem ssq : s v^2=1-v^2:=Real.sq_sqrt (cpos V W).le
theorem zlim_square (q : ℝ) : zlim v q^2=(1-v^2)*cos q^2:=by rw [zlim,mul_pow,ssq V W,sq_abs]
theorem limit_D_pos (q : ℝ) : 0<1-zlim v q^2 := by
  rw [zlim_square V W]
  have h:cos q^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq q]
  nlinarith [mul_le_mul_of_nonneg_left h (cpos V W).le,sq_pos_of_pos V]

theorem lower_limit : Tendsto (fun n=>lower (P n).w) atTop (𝓝 0) := by
  have H := (tendsto_const_nhds (x:=(1:ℝ))).div ((omega_limit V W).pow 2) (by norm_num)
  simpa [lower] using H.const_sub 1
theorem upper_limit : Tendsto (fun n=>upper v (P n).w) atTop (𝓝 (1-v^2)) := by
  have H := (tendsto_const_nhds (x:=v^2)).div ((omega_limit V W).pow 2) (by norm_num)
  simpa [upper] using H.const_sub 1

theorem qz_limit (q : ℝ) : Tendsto (fun n=>(P n).qz q) atTop (𝓝 (zlim v q)) := by
  have U:=upper_limit V W
  have A:=lower_limit V W
  have J: Tendsto (fun n=>upper v (P n).w-(upper v (P n).w-lower (P n).w)*sin q^2) atTop
      (𝓝 ((1-v^2)*cos q^2)) := by
    convert U.sub ((U.sub A).mul_const (sin q^2)) using 1
    simp
    linear_combination (1-v^2)*(Real.sin_sq_add_cos_sq q)
  have K:=J.sqrt
  rw [Real.sqrt_mul (cpos V W).le,Real.sqrt_sq_eq_abs] at K
  apply K.congr
  intro n
  change Real.sqrt (upper (P n).v (P n).w- (upper (P n).v (P n).w-lower (P n).w)*sin q^2)=(P n).qz q
  rw [←(P n).qz_sq,Real.sqrt_sq ((P n).qz_bounds q).1.le]

theorem lower_div_bound (n : ℕ) (q : ℝ) :
    0≤lower (P n).w/(P n).qz q ∧
      lower (P n).w/(P n).qz q≤Real.sqrt (lower (P n).w) := by
  let a:=lower (P n).w
  let z:=(P n).qz q
  have A:0<a:=(P n).order.1
  have Z:0<z:=((P n).qz_bounds q).1
  have e:Real.sqrt a≤z:=by
    rw [←Real.sqrt_sq Z.le]
    exact Real.sqrt_le_sqrt ((P n).qz_bounds q).2.1
  refine ⟨div_nonneg A.le Z.le,(div_le_iff₀ Z).mpr ?_⟩
  nlinarith [Real.sq_sqrt A.le,mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg a)]

theorem k_bound (n : ℕ) : 0≤ -(P n).k ∧ -(P n).k≤lower (P n).w := by
  let p:=P n
  have eq:-p.k=(p.w-1)*(p.w+p.v^2)/p.w^2:=by unfold Params.k c;field_simp [p.wpos.ne'];ring
  have ea:lower p.w=(p.w-1)*(p.w+1)/p.w^2:=by unfold lower;field_simp [p.wpos.ne'];ring
  rw [eq,ea]
  refine ⟨div_nonneg (mul_nonneg (by linarith [p.wgt]) (by linarith [p.wpos,sq_nonneg p.v])) (sq_nonneg p.w),?_⟩
  apply div_le_div_of_nonneg_right _ (sq_nonneg p.w)
  apply mul_le_mul_of_nonneg_left _ (by linarith [p.wgt])
  nlinarith [p.vlt,p.vpos,mul_pos p.vpos (sub_pos.mpr p.vlt)]

theorem lower_div_limit (q : ℝ) : Tendsto (fun n=>lower (P n).w/(P n).qz q) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>(lower_div_bound V W n q).1) (fun n=>(lower_div_bound V W n q).2)
  simpa using (lower_limit V W).sqrt

theorem k_div_limit (q : ℝ) : Tendsto (fun n=>(P n).k/(P n).qz q) atTop (𝓝 0) := by
  have H:=lower_div_limit V W q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using H.neg) tendsto_const_nhds
  · exact Eventually.of_forall (fun n=>by
      rw [←neg_div]
      exact div_le_div_of_nonneg_right (by linarith [(k_bound V W n).2]) ((P n).qz_bounds q).1.le)
  · exact Eventually.of_forall (fun n=>div_nonpos_of_nonpos_of_nonneg (by linarith [(k_bound V W n).1]) ((P n).qz_bounds q).1.le)

theorem excess_limit (q : ℝ) : Tendsto (fun n=>(P n).excessDensity q) atTop (𝓝 (zlim v q)):=by
  simpa [Params.excessDensity] using (qz_limit V W q).add (k_div_limit V W q)

theorem mom_limit (q : ℝ) : Tendsto (fun n=>(P n).momentumDensity q) atTop (𝓝 (momlim v q)):=by
  have Z:=qz_limit V W q
  have D:= (Z.pow 2).const_sub 1
  have H:=(((Z.sub (lower_div_limit V W q)).const_mul v).div D (limit_D_pos V W q).ne')
  have E (n:ℕ) : v*((P n).qz q-lower (P n).w/(P n).qz q)/(1-(P n).qz q^2)=(P n).momentumDensity q:=by
    unfold Params.momentumDensity Params.qD
    rw [show (P n).v=v by rfl]
    field_simp [((P n).qz_bounds q).1.ne',((P n).qD_pos q).ne',
      show 1-(P n).qz q^2≠0 from ((P n).qD_pos q).ne'] <;> ring
  have H' := H.congr E
  simpa [momlim] using H'

theorem excess_dom (n : ℕ) (q : ℝ) : ‖(P n).excessDensity q‖≤1 := by
  let p:=P n
  have hh:=p.qz_bounds q
  have kz:=k_bound V W n
  have z1:p.qz q≤1:=by nlinarith [hh.2.2.2,hh.1]
  have a: -p.k≤p.qz q^2:=kz.2.trans hh.2.1
  have e:0≤p.excessDensity q:=by
    unfold Params.excessDensity
    have e1:(-p.qz q)≤p.k/p.qz q:=(le_div_iff₀ hh.1).mpr (by nlinarith [a])
    linarith
  rw [Real.norm_eq_abs,abs_of_nonneg e,Params.excessDensity]
  have e1:p.k/p.qz q≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith [kz.1]) hh.1.le
  linarith

theorem mom_dom (n : ℕ) (q : ℝ) : ‖(P n).momentumDensity q‖≤4/v := by
  let p:=P n
  have hz:=p.qz_bounds q
  have hd:=p.qD_pos q
  have z1:p.qz q≤1:=by nlinarith [hz.2.2.2,hz.1]
  have w2:p.w^2≤4:=by nlinarith [omega_le_two V W n,p.wpos,sq_nonneg (2-p.w)]
  have d1:v^2/4≤p.qD q:=by
    have h1:v^2/4≤v^2/p.w^2:=div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos p.wpos) w2
    have h2:p.qz q^2≤1-v^2/p.w^2:=hz.2.2.1
    unfold Params.qD;linarith
  have non:0≤p.momentumDensity q:=by
    unfold Params.momentumDensity
    exact div_nonneg (mul_nonneg p.vpos.le (sub_nonneg.mpr hz.2.1)) (mul_nonneg hz.1.le hd.le)
  rw [Real.norm_eq_abs,abs_of_nonneg non,Params.momentumDensity]
  apply (div_le_iff₀ (mul_pos hz.1 hd)).mpr
  -- direct product estimate avoids dividing by a vanishing turning point.
  have K : v ≤ (4/v)*p.qD q := by
    have M:=mul_le_mul_of_nonneg_left d1 (show 0≤4/v by positivity)
    have e:(4/v)*(v^2/4)=v:=by field_simp [V.ne']
    linarith
  have A : p.qz q^2-lower p.w≤p.qz q:=by
    nlinarith [mul_le_mul_of_nonneg_left z1 hz.1.le,p.order.1]
  calc
    v*(p.qz q^2-lower p.w)≤v*p.qz q:=mul_le_mul_of_nonneg_left A V.le
    _≤(4/v)*p.qD q*p.qz q:=mul_le_mul_of_nonneg_right K hz.1.le
    _=(4/v)*(p.qz q*p.qD q):=by ring

theorem integrated_excess_limit : Tendsto (fun n=>∫ q in 0..π,(P n).excessDensity q) atTop
    (𝓝 (∫ q in 0..π,zlim v q)) := by
  have H:= MeasureTheory.tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioc (0:ℝ) π))
    (F:=fun n q=>(P n).excessDensity q) (f:=zlim v) (fun _=> (1:ℝ))
    (fun n=>(P n).excess_cont.aestronglyMeasurable) ((intervalIntegrable_const (a:=0) (b:=π) (c:=(1:ℝ))).1)
    (fun n=>Eventually.of_forall (excess_dom V W n)) (Eventually.of_forall (excess_limit V W))
  simpa only [←intervalIntegral.integral_of_le Real.pi_pos.le] using H

theorem integrated_mom_limit : Tendsto (fun n=>∫ q in 0..π,(P n).momentumDensity q) atTop
    (𝓝 (∫ q in 0..π,momlim v q)) := by
  have H:= MeasureTheory.tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioc (0:ℝ) π))
    (F:=fun n q=>(P n).momentumDensity q) (f:=momlim v) (fun _=> (4/v:ℝ))
    (fun n=>(P n).momentum_cont.aestronglyMeasurable) ((intervalIntegrable_const (a:=0) (b:=π) (c:=(4/v:ℝ))).1)
    (fun n=>Eventually.of_forall (mom_dom V W n)) (Eventually.of_forall (mom_limit V W))
  simpa only [←intervalIntegral.integral_of_le Real.pi_pos.le] using H

end AdS5CFT4.Perturbative.FiniteMagnon
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.integrated_excess_limit
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.integrated_mom_limit
