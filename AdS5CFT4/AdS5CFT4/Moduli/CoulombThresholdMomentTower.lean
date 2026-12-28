import AdS5CFT4.Moduli.CoulombThresholdInverseMoment
/-! Genuine improper inverse spectral moments, with positive thresholds.
Candidate from the moduli route; check this module independently. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Real Filter Set MeasureTheory
open scoped Topology

def towerRadial (a : ℝ) (n : ℕ) (s : ℝ) : ℝ := inverseT a s / s^(n+3)
def towerPrim (a : ℝ) (n : ℕ) (s : ℝ) : ℝ := (inverseT a s)^3 / s^(n+2)
def towerCoeff : ℕ → ℝ
 | 0 => 4/15
 | n+1 => ((n:ℝ)+2)*towerCoeff n/((n:ℝ)+7/2)
lemma towerCoeff_pos (n : ℕ) : 0<towerCoeff n := by
 induction n with
 | zero => norm_num [towerCoeff]
 | succ n ih => rw [towerCoeff]; positivity
lemma tower_nonneg {a s : ℝ} (ap : 0<a) (hs : a<s) (n : ℕ) : 0 ≤ towerRadial a n s := by
 have sp := ap.trans hs
 unfold towerRadial inverseT
 positivity
lemma tower_succ (a : ℝ) (n : ℕ) (s : ℝ) : towerRadial a (n+1) s = towerRadial a n s / s := by
 unfold towerRadial
 rw [show n+1+3=n+3+1 by omega,pow_succ,div_div]
lemma tower_integrable {a : ℝ} (ap : 0<a) (n : ℕ) : IntegrableOn (towerRadial a n) (Ioi a) := by
 induction n with
 | zero => exact (actual_inverse_radial_integral ap).1
 | succ n ih =>
   have M : Measurable (towerRadial a (n+1)) := by unfold towerRadial inverseT;fun_prop
   apply (ih.div_const a).mono' M.aestronglyMeasurable
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
   rw [Real.norm_eq_abs,abs_of_nonneg (tower_nonneg ap hs (n+1)),tower_succ]
   exact div_le_div_of_nonneg_left (tower_nonneg ap hs n) ap hs.le
lemma tower_jet {a s : ℝ} (ap : 0<a) (H : a<s) (n : ℕ) :
 HasDerivAt (towerPrim a n) ((((n:ℝ)+7/2)*a)*towerRadial a (n+1) s-((n:ℝ)+2)*towerRadial a n s) s := by
 let t := inverseT a s
 have sp : 0<s := ap.trans H
 have P : 0<1-a/s := sub_pos.mpr ((div_lt_one sp).mpr H)
 have tp : 0<t := sqrt_pos.mpr P
 have Q : t^2=1-a/s := sq_sqrt P.le
 have D := ((invT_jet ap H).pow 3).div ((hasDerivAt_id s).pow (n+2)) (pow_ne_zero _ sp.ne')
 apply D.congr_deriv
 change (3*t^(3-1)*(a/(2*s^2*t))*s^(n+2)-t^3*((((n+2:ℕ):ℝ))*s^(n+2-1)*1))/(s^(n+2))^2 = (((n:ℝ)+7/2)*a)*(t/s^(n+1+3))-((n:ℝ)+2)*(t/s^(n+3))
 rw [show n+2-1=n+1 by omega,show n+1+3=n+4 by omega,Nat.cast_add]
 norm_num only [Nat.cast_ofNat,mul_one]
 have E : t^3=t*(1-a/s) := by rw [pow_succ t 2,Q];ring
 rw [E]
 simp only [pow_add]
 field_simp [sp.ne',tp.ne',pow_ne_zero _ sp.ne'] <;> ring
lemma tower_cont {a : ℝ} (ap : 0<a) (n : ℕ) : ContinuousAt (towerPrim a n) a := by
 have U : ContinuousAt (fun s:ℝ=>1-a/s) a := continuousAt_const.sub (continuousAt_const.div continuousAt_id ap.ne')
 have T : ContinuousAt (inverseT a) a := Real.continuous_sqrt.continuousAt.comp U
 exact (T.pow 3).div (continuousAt_id.pow (n+2)) (pow_ne_zero _ ap.ne')
lemma tower_top (a : ℝ) (n : ℕ) : Tendsto (towerPrim a n) atTop (𝓝 0) := by
 have I : Tendsto (fun s:ℝ=>a/s) atTop (𝓝 0) := by
   simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero:Tendsto (fun s:ℝ=>s⁻¹) atTop (𝓝 0)).const_mul a
 have A : Tendsto (fun s:ℝ=>1-a/s) atTop (𝓝 1) := by simpa using I.const_sub 1
 have T : Tendsto (inverseT a) atTop (𝓝 1) := by
   have U:Tendsto Real.sqrt (𝓝 (1:ℝ)) (𝓝 1):=by simpa using (Real.continuous_sqrt.continuousAt (x:=(1:ℝ))).tendsto
   exact U.comp A
 have V := (tendsto_inv_atTop_zero:Tendsto (fun s:ℝ=>s⁻¹) atTop (𝓝 0)).pow (n+2)
 have Z : (0:ℝ)^(n+2)=0 := zero_pow (by omega)
 rw [Z] at V
 change Tendsto (fun s : ℝ => (inverseT a s)^3 / s^(n+2)) atTop (𝓝 0)
 simpa [div_eq_mul_inv,inv_pow] using (T.pow 3).mul V
lemma tower_recurrence {a : ℝ} (ap : 0<a) (n : ℕ) :
 (((n:ℝ)+7/2)*a)*(∫ s in Ioi a,towerRadial a (n+1) s) = ((n:ℝ)+2)*(∫ s in Ioi a,towerRadial a n s) := by
 have X := (tower_integrable ap (n+1)).const_mul (((n:ℝ)+7/2)*a)
 have Y := (tower_integrable ap n).const_mul ((n:ℝ)+2)
 have E := integral_Ioi_of_hasDerivAt_of_tendsto (tower_cont ap n).continuousWithinAt (fun s hs => tower_jet ap hs n) (X.sub Y) (tower_top a n)
 rw [integral_sub X Y,integral_const_mul,integral_const_mul] at E
 have z : towerPrim a n a=0 := by simp [towerPrim,inverseT,ap.ne']
 rw [z,sub_zero] at E
 exact sub_eq_zero.mp E
theorem actual_radial_moment_tower {a : ℝ} (ap : 0<a) (n : ℕ) :
 (∫ s in Ioi a,towerRadial a n s)=towerCoeff n/a^(n+2) := by
 induction n with
 | zero =>
   change (∫ s in Ioi a,inverseT a s/s^3)=(4/15)/a^2
   rw [(actual_inverse_radial_integral ap).2]
   ring
 | succ n ih =>
   have R := tower_recurrence ap n
   rw [ih] at R
   have nz : (((n:ℝ)+7/2)*a)≠0 := by positivity
   apply (mul_left_cancel₀ nz)
   rw [R,towerCoeff,show n+1+2=n+2+1 by omega,pow_succ]
   field_simp [ap.ne',pow_ne_zero _ ap.ne'] <;> ring
def towerSpectral (m : ℝ) (n : ℕ) (s : ℝ) : ℝ := threshold m s/s^(n+3)
theorem actual_spectral_moment_tower {m : ℝ} (mp : 0<m) (n : ℕ) :
 Integrable (towerSpectral m n) ∧ (∫ s:ℝ,towerSpectral m n s)=towerCoeff n/(16*π^2*(4*m^2)^(n+2)) := by
 have a : 0<4*m^2 := by positivity
 have E : towerSpectral m n=(Ioi (4*m^2)).indicator (fun s:ℝ=>towerRadial (4*m^2) n s/(16*π^2)) := by
   funext s
   unfold towerSpectral threshold indicator towerRadial inverseT
   by_cases H:4*m^2<s <;> simp [H] <;> ring
 rw [E]
 refine ⟨(integrable_indicator_iff measurableSet_Ioi).mpr ((tower_integrable a n).div_const _),?_⟩
 rw [integral_indicator measurableSet_Ioi,integral_div,actual_radial_moment_tower a n]
 ring
#print axioms actual_spectral_moment_tower
end AdS5CFT4.Moduli.CoulombThreshold
