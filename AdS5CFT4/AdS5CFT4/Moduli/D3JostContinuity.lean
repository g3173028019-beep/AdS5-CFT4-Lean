import AdS5CFT4.Moduli.D3JostGamma

/-! The same outgoing integral reaches both the free spherical-wave
amplitude at infinity and the finite x⁴φ datum at the origin. The
extension to the imaginary ray uses a single absolutely integrable
Gamma majorant. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Jost
open Complex Real Set Filter MeasureTheory
open scoped Topology
def Box:Set (ℝ×ℝ):=Icc 0 2 ×ˢ Icc 0 1
def major(t:ℝ):ℝ:=base t*(9+2*t^2)
theorem base_pos {t:ℝ}(h:0≤t):0≤base t:=mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h _)
theorem major_int:IntegrableOn major (Ioi 0):=by
  have t1:=native_integrable p (by norm_num [p])
  have t2:=native_integrable (p+2) (by norm_num [p])
  apply ((t1.const_mul 9).add (t2.const_mul 2)).congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  change 0<t at ht
  simp [base,major,Real.rpow_add ht];ring

theorem power_bound {s:ℝ}(hs:0≤s):s^p≤1+s^2:=by
  by_cases h:s≤1
  · have e:=Real.rpow_le_one hs h (by norm_num [p] :0≤p);linarith [sq_nonneg s]
  · have e:=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num [p] : p≤2)
    norm_num at e;linarith

theorem bound {a b t:ℝ}(q:(a,b)∈Box)(ht:0<t):‖integrand a b t‖≤major t :=by
  obtain ⟨⟨h0,h2⟩,⟨b0,b1⟩⟩:=q
  have n:‖ray a b t‖≤2+t:=by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0,abs_of_nonneg b0,abs_of_pos ht]
    nlinarith [mul_nonneg (sub_nonneg.mpr b1) ht.le]
  rw [integrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (base_pos ht.le),
    Complex.norm_cpow_real,major]
  apply mul_le_mul_of_nonneg_left _ (base_pos ht.le)
  have s:=power_bound (norm_nonneg (ray a b t))
  have n2:=sq_le_sq₀ (norm_nonneg (ray a b t)) (by positivity :0≤2+t) |>.mpr n
  nlinarith [sq_nonneg (t-2)]

theorem ray_cont_pow (x:ℂ)(xr:0≤x.re):ContinuousAt (fun z:ℂ↦z^(p:ℂ)) x :=
  Complex.continuousAt_cpow_const_of_re_pos (Or.inl xr) (by norm_num [p])
theorem ct_t {a b:ℝ}(q:(a,b)∈Box):ContinuousOn (integrand a b) (Ioi 0) :=by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have re0:0≤(ray a b t).re:=by simpa [ray] using q.1.1
  have c:ContinuousAt (fun s↦ray a b s) t:=by unfold ray;fun_prop
  exact (show ContinuousAt (fun s:ℝ↦(base s:ℂ)) t by unfold base p;fun_prop (disch:=positivity)).mul ((ray_cont_pow _ re0).comp c)

theorem moment_box:ContinuousOn (fun Q:ℝ×ℝ↦moment Q.1 Q.2) Box :=by
  apply continuousOn_of_dominated (μ:=volume.restrict (Ioi 0)) (bound:=major)
  · intro q h;exact (ct_t h).aestronglyMeasurable measurableSet_Ioi
  · intro q h;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht using bound h ht
  · exact major_int
  · apply Filter.Eventually.of_forall;intro t q h
    have re0:0≤(ray q.1 q.2 t).re:=by simpa [ray] using h.1.1
    have c:ContinuousAt (fun q:ℝ×ℝ↦ray q.1 q.2 t) q := by unfold ray;fun_prop
    change ContinuousWithinAt (fun z : ℝ×ℝ ↦ (base t:ℂ) * (ray z.1 z.2 t)^(p:ℂ)) Box q
    exact (continuousAt_const.mul (ContinuousAt.comp (f:=fun z:ℝ×ℝ↦ray z.1 z.2 t) (ray_cont_pow _ re0) c)).continuousWithinAt

theorem scales {c:ℝ}(hc:0<c)(a b:ℝ) :
    moment (c*a) (c*b)=((c^p:ℝ):ℂ)*moment a b :=by
  unfold moment;rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t _
  have e:ray (c*a) (c*b) t=(c:ℂ)*ray a b t:=by simp [ray];ring
  simp only [integrand,e,Complex.ofReal_mul_cpow hc.le,Complex.ofReal_cpow hc.le];ring

#print axioms moment_box
end AdS5CFT4.Moduli.Absorb.Jost
