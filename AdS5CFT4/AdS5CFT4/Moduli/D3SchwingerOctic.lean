import AdS5CFT4.Moduli.D3SchwingerOcticForm

/-! The quartic-subtracted *actual proper-time integral*, not only a
jet of its integrand. Local Taylor control is combined with a global
exponential bound at large proper times; this gives the true zero F⁶
coefficient and the nonzero F⁸ coefficient of a complex W multiplet. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real Set Filter MeasureTheory
open scoped Topology

theorem octic_cont : Continuous octicQuot := by
  apply continuous_iff_continuousAt.mpr; intro x
  by_cases h:x=0
  · simpa [h] using proper_time_octic_value
  · have c : ContinuousAt (fun t:ℝ↦(form t-1)/t^4) x :=
      (form_cont.continuousAt.sub (continuousAt_const (y:=(1:ℝ)))).div (continuousAt_id.pow 4) (pow_ne_zero 4 h)
    apply c.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds h] with t ht
    simp [octicQuot,ht]

theorem octic_bound : ∃C:ℝ,0<C ∧ ∀t,|octicQuot t|≤C*exp (2*|t|) := by
  obtain ⟨x,_,hx⟩:=isCompact_Icc.exists_isMaxOn
    (s:=Icc (-1:ℝ) 1) ⟨0,by constructor <;> norm_num⟩ octic_cont.abs.continuousOn
  let C:= |octicQuot x|+2
  have hc:0<C := by unfold C; positivity
  refine ⟨C,hc,?_⟩; intro t
  have et : 1≤exp (2*|t|) := Real.one_le_exp (by positivity)
  by_cases h : |t|≤1
  · have inside : t∈Icc (-1:ℝ) 1 := abs_le.mp h
    exact (hx inside).trans ((show |octicQuot x|≤C by unfold C; linarith).trans (le_mul_of_one_le_right hc.le et))
  · have hh:1≤|t| := le_of_not_ge h
    have nz:t≠0 := by intro e; simp [e] at h
    rw [octicQuot,if_neg nz,abs_div,abs_pow]
    calc
      _ ≤ |form t-1| := div_le_self (abs_nonneg _) (one_le_pow₀ hh)
      _ ≤ form t+1 := abs_le.mpr ⟨by linarith [(form_bounds t).1],by linarith⟩
      _ ≤ 2*exp (2*|t|) := by linarith [(form_bounds t).2]
      _ ≤ C*exp (2*|t|) := mul_le_mul_of_nonneg_right (by unfold C; linarith [abs_nonneg (octicQuot x)]) (exp_pos _).le

theorem fifth_moment {m:ℝ} (hm:0<m) : (∫s in Ioi (0:ℝ),s^5*exp (-m*s))=120/m^6 := by
  have e:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=6) (r:=m) (by norm_num) hm
  norm_num [Real.Gamma_nat_eq_factorial,Nat.factorial] at e
  simpa [div_eq_mul_inv,mul_comm (120:ℝ)] using e

def octicMoment (m B s:ℝ) := s^5*exp (-m*s)*octicQuot (|B| * s)

theorem bounded_moment {m B C:ℝ} (hc:0<C) (hb:|B|≤m/4)
    (H:∀t,|octicQuot t|≤C*exp (2*|t|)) {s:ℝ} (hs:0<s) :
    ‖octicMoment m B s‖≤C*(s^5*exp (-(m/2)*s)) := by
  simp only [octicMoment,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hs,abs_of_pos (exp_pos _)]
  calc
    _ ≤ s^5*exp (-m*s)*(C*exp (2*abs (|B| * s))) := mul_le_mul_of_nonneg_left (H _) (by positivity)
    _ = C*(s^5*exp ((-m+2*|B|)*s)) := by rw [abs_mul,abs_abs,abs_of_pos hs,add_mul,Real.exp_add]; ring
    _ ≤ _ := by gcongr; nlinarith [mul_le_mul_of_nonneg_right hb hs.le]

theorem moment_limit {m:ℝ} (hm:0<m) :
    Tendsto (fun B:ℝ↦∫s in Ioi (0:ℝ),octicMoment m B s) (𝓝[≠] 0) (𝓝 (1/(2*m^6))) := by
  obtain ⟨C,hc,H⟩:=octic_bound
  have small : ∀ᶠ B in 𝓝 (0:ℝ), |B|<m/4 := continuous_abs.continuousAt
    (Iio_mem_nhds (show |(0:ℝ)|<m/4 by rw [abs_zero]; positivity))
  have ie := Integrable.of_integral_ne_zero (by rw [fifth_moment (show 0<m/2 by positivity)]; positivity)
  have lim : Tendsto (fun B:ℝ↦∫s in Ioi (0:ℝ),octicMoment m B s) (𝓝[≠] 0)
      (𝓝 (∫s in Ioi (0:ℝ),s^5*exp (-m*s)*(1/240))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s:ℝ↦C*(s^5*exp (-(m/2)*s)))
    · exact Filter.Eventually.of_forall fun B↦((show Continuous (fun s:ℝ↦s^5*exp (-m*s)) by fun_prop).mul
        (octic_cont.comp (show Continuous (fun s:ℝ↦|B| * s) by fun_prop))).aestronglyMeasurable
    · filter_upwards [small.filter_mono nhdsWithin_le_nhds] with B h
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact bounded_moment hc h.le H hs
    · exact ie.const_mul C
    · filter_upwards with s
      have c:Continuous (fun B:ℝ↦octicMoment m B s) :=
        continuous_const.mul (octic_cont.comp (show Continuous (fun B:ℝ↦|B| * s) by fun_prop))
      simpa [octicMoment,octicQuot] using (c.continuousAt (x:=0)).continuousWithinAt.tendsto (s:={0}ᶜ)
  rw [integral_mul_const,fifth_moment hm] at lim
  convert lim using 1; congr 1; ring

theorem exact_subtracted_moment {M B:ℝ} (hM:0<M) (hB:B≠0) (hb:|B|≤M^2/4) :
    (singleRoot M B-B^4/(16*π^2*M^4))/B^8=(1/(16*π^2))*
      ∫s in Ioi (0:ℝ),octicMoment (M^2) B s := by
  let m:=M^2
  have hm:0<m := by unfold m; positivity
  have v (s:ℝ) (hs:0<s) :
      (proper m B s-s*exp (-m*s))/B^4=octicMoment m B s := by
    have nz:|B| * s≠0 := mul_ne_zero (abs_ne_zero.mpr hB) hs.ne'
    have a:|B|^4=B^4 := by rw [show 4=2*2 by rfl,pow_mul,pow_mul,sq_abs]
    simp only [octicMoment,octicQuot,if_neg nz,proper,mul_pow |B| s,a]
    field_simp <;> ring
  have free : Integrable (fun s:ℝ↦s*exp (-m*s)) (volume.restrict (Ioi 0)) := Integrable.of_integral_ne_zero (by rw [first_moment hm]; positivity)
  have d := Integrable.of_integral_ne_zero (by rw [first_moment (show 0<m/2 by positivity)]; positivity)
  have cn : Continuous (proper m B) := (show Continuous (fun s:ℝ↦s*exp (-m*s)) by fun_prop).mul
    (form_cont.comp (show Continuous (fun s:ℝ↦|B| * s) by fun_prop))
  have full := d.mono' cn.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact small_field_bound hs hb)
  have eqn := setIntegral_congr_fun (μ:=(volume:Measure ℝ)) (s:=Ioi (0:ℝ)) measurableSet_Ioi (fun s hs↦v s hs)
  simp only [div_eq_mul_inv,integral_mul_const,integral_sub full free,first_moment hm] at eqn
  have normed:=singleRoot_normalized M hB
  change singleRoot M B/B^4=1/(16*π^2)*(∫s in Ioi (0:ℝ),proper m B s) at normed
  rw [←eqn]
  unfold m at *
  field_simp [Real.pi_pos.ne',hM.ne',hB] at normed ⊢
  linear_combination (norm:=ring_nf) M^4*normed

theorem actual_F8 {M:ℝ} (hM:0<M) :
    Tendsto (fun B↦(singleRoot M B-B^4/(16*π^2*M^4))/B^8) (𝓝[≠] 0) (𝓝 (1/(32*π^2*M^12))) := by
  have h:=(moment_limit (show 0<M^2 by positivity)).const_mul (1/(16*π^2))
  rw [show 1/(16*π^2)*(1/(2*(M^2)^6))=1/(32*π^2*M^12) by ring] at h
  have small : ∀ᶠ B in 𝓝 (0:ℝ), |B|<M^2/4 := continuous_abs.continuousAt (Iio_mem_nhds (show |(0:ℝ)|<M^2/4 by rw [abs_zero]; positivity))
  apply h.congr'; filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with B nz hb
  exact (exact_subtracted_moment hM nz hb.le).symm

theorem actual_F6_vanish {M:ℝ} (hM:0<M) :
    Tendsto (fun B↦(singleRoot M B-B^4/(16*π^2*M^4))/B^6) (𝓝[≠] 0) (𝓝 0) := by
  have p : Tendsto (fun B:ℝ↦B^2) (𝓝[≠] 0) (𝓝 0) := ((show Continuous (fun B:ℝ↦B^2) by fun_prop).tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds
  have e := (actual_F8 hM).mul p
  rw [mul_zero] at e
  apply e.congr'; filter_upwards [self_mem_nhdsWithin] with B nz
  have n:B≠0:=nz; field_simp

#print axioms actual_F8
#print axioms actual_F6_vanish
end AdS5CFT4.Moduli.Schwinger
