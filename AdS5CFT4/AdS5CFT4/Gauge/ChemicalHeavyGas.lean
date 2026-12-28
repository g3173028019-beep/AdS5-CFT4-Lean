import AdS5CFT4.Moduli.D3ThermalProbeWeakGas
/-! Real chemical-potential shift of the independently verified
weak free massive W gas (not imaginary temporal holonomy).
The heavy modes on a sufficiently separated Coulomb background
are above the shifted Bose bound. Their actual Gaussian thermal
pressure is positive, integrable and tends to zero exponentially;
the unstable light zero modes are not included in this determinant.
-/
noncomputable section
namespace AdS5CFT4.Gauge.ChemicalHeavy
open Real MeasureTheory Set Filter
open AdS5CFT4.Moduli.ThermalProbe.Weak (energy energy_bounds log_bound exp_radial_integral)
open scoped BigOperators Topology
def shifted(β d m p:ℝ):ℝ:=exp (-β*(energy m p-d))
def integrand(β d m p:ℝ)(B F:ℕ):ℝ:=p^2*((B:ℝ)*(-log (1-shifted β d m p))+(F:ℝ)*log (1+shifted β d m p))
def envelope(β m p:ℝ)(B F:ℕ):ℝ:=((2*B+F:ℕ):ℝ)*exp (-β*m/4)*(p^2*exp (-(β/2)*p))
def pressure(β d m:ℝ)(B F:ℕ):ℝ:=1/(2*π^2*β)*∫p in Ioi (0:ℝ),integrand β d m p B F

theorem actual_shifted_gap {m p d:ℝ}(hm:0≤m)(hp:0≤p)(h:4*|d|≤m):
    m/4+p/2≤energy m p-d:=by
  obtain ⟨_,_,e⟩:=energy_bounds hm hp
  linarith [le_abs_self d]
theorem actual_shifted_bound {β m p d:ℝ}(hβ:0<β)(hm:0≤m)(hp:0≤p)
    (h:4*|d|≤m)(L:log 2≤β*m/4)(B F:ℕ):
    0≤ integrand β d m p B F ∧ integrand β d m p B F≤ envelope β m p B F:=by
  have e:=actual_shifted_gap hm hp h
  have Q:0<shifted β d m p:=exp_pos _
  have H:shifted β d m p≤1/2:=by
    unfold shifted
    have A:exp (-β*(energy m p-d))≤exp (-log 2):=exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left e hβ.le,mul_nonneg hβ.le hp])
    rw [exp_neg,exp_log (by norm_num)] at A
    simpa [one_div] using A
  have S:shifted β d m p≤exp (-β*m/4)*exp (-(β/2)*p):=by
    unfold shifted
    rw [←exp_add]
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left e hβ.le])
  obtain ⟨b0,b1,f0,f1⟩:=log_bound Q.le H
  unfold integrand envelope
  have B0:0≤(B:ℝ):=by positivity
  have F0:0≤(F:ℝ):=by positivity
  constructor
  · positivity
  · have W:(B:ℝ)*(-log (1-shifted β d m p))+(F:ℝ)*log (1+shifted β d m p)≤
        ((2*B+F:ℕ):ℝ)*shifted β d m p:=by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left b1 B0,mul_le_mul_of_nonneg_left f1 F0]
    calc
      _≤p^2*(((2*B+F:ℕ):ℝ)*shifted β d m p):=mul_le_mul_of_nonneg_left W (sq_nonneg _)
      _≤p^2*(((2*B+F:ℕ):ℝ)*(exp (-β*m/4)*exp (-(β/2)*p))):=by gcongr
      _=_:=by ring

theorem actual_envelope_integrable {β:ℝ}(hβ:0<β)(m:ℝ)(B F:ℕ):
    IntegrableOn (envelope β m · B F) (Ioi 0):=by
  have I:IntegrableOn (fun p:ℝ=>p^2*exp (-(β/2)*p)) (Ioi 0):=by
    apply Integrable.of_integral_ne_zero
    rw [exp_radial_integral hβ]
    positivity
  exact I.const_mul _
theorem actual_heavy_integrable {β m d:ℝ}(hβ:0<β)(hm:0≤m)(h:4*|d|≤m)(L:log 2≤β*m/4)(B F:ℕ):
    IntegrableOn (fun p=>integrand β d m p B F) (Ioi 0):=by
  have M:Measurable (fun p:ℝ=>integrand β d m p B F):=by unfold integrand shifted energy;fun_prop
  apply (actual_envelope_integrable hβ m B F).mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  obtain ⟨a,b⟩:=actual_shifted_bound hβ hm hp.le h L B F
  rw [Real.norm_of_nonneg a]
  exact b
theorem actual_pressure_bound {β m d:ℝ}(hβ:0<β)(hm:0≤m)(h:4*|d|≤m)(L:log 2≤β*m/4)(B F:ℕ):
    0≤pressure β d m B F ∧
    pressure β d m B F≤8*((2*B+F:ℕ):ℝ)/(π^2*β^4)*exp (-β*m/4):=by
  have I:=actual_heavy_integrable hβ hm h L B F
  have N:0≤∫p in Ioi (0:ℝ),integrand β d m p B F:=by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact (actual_shifted_bound hβ hm hp.le h L B F).1
  have M:(∫p in Ioi (0:ℝ),integrand β d m p B F)≤∫p in Ioi (0:ℝ),envelope β m p B F:=by
    apply integral_mono_ae I (actual_envelope_integrable hβ m B F)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact (actual_shifted_bound hβ hm hp.le h L B F).2
  have E:(∫p in Ioi (0:ℝ),envelope β m p B F)=
    ((2*B+F:ℕ):ℝ)*exp (-β*m/4)*(16/β^3):=by
    unfold envelope
    rw [integral_const_mul,exp_radial_integral hβ]
  rw [E] at M
  unfold pressure
  constructor
  · positivity
  · calc
      _≤1/(2*π^2*β)*(((2*B+F:ℕ):ℝ)*exp (-β*m/4)*(16/β^3)):=mul_le_mul_of_nonneg_left M (by positivity)
      _=_:=by field_simp [pi_ne_zero,hβ.ne'] <;>ring
theorem actual_shifted_heavy_tail {β:ℝ}(hβ:0<β)(d:ℝ)(B F:ℕ):
    Tendsto (fun m=>pressure β d m B F) atTop (𝓝 0):=by
  have Q:Tendsto (fun m:ℝ=>exp (-β*m/4)) atTop (𝓝 0):=by
    have V:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (β/4) (by positivity:0<β/4)
    apply V.congr'
    filter_upwards with m
    rw [rpow_zero,one_mul]
    congr 1 <;>ring
  have Z:=Q.const_mul (8*((2*B+F:ℕ):ℝ)/(π^2*β^4))
  simp only [mul_zero] at Z
  have L:∀ᶠm:ℝ in atTop,0≤pressure β d m B F ∧
      pressure β d m B F≤8*((2*B+F:ℕ):ℝ)/(π^2*β^4)*exp (-β*m/4):=by
    filter_upwards [eventually_gt_atTop (max (4*|d|) (4*log 2/β)),eventually_gt_atTop (0:ℝ)]
      with m hm mp
    have M:4*log 2/β<m:=(le_max_right _ _).trans_lt hm
    have N:= (div_lt_iff₀ hβ).mp M
    exact actual_pressure_bound hβ mp.le ((le_max_left _ _).trans_lt hm).le (by nlinarith) B F
  apply squeeze_zero' _ _ Z
  · filter_upwards [L] with m h;exact h.1
  · filter_upwards [L] with m h;exact h.2
#print axioms actual_shifted_bound
#print axioms actual_pressure_bound
#print axioms actual_shifted_heavy_tail
end AdS5CFT4.Gauge.ChemicalHeavy
