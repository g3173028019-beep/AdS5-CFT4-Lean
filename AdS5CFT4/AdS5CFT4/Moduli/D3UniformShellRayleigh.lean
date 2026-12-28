import AdS5CFT4.Moduli.D3UniformShellBessel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Positive spectrum bound through the actual Bessel quadratic form
and the physical shell flux matching. The regular branch class
explicitly specifies continuous value/slope to x=0 and finite
centrifugal energy; no classification of every singular solution at
the endpoint is smuggled into the theorem. The identity permits both
even/Neumann and odd/Dirichlet branches without asserting completeness.
-/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell
open Set MeasureTheory
open scoped Interval

structure RegularBessel (ell:ℕ) (K:ℝ) where
  u : ℝ→ℝ
  du : ℝ→ℝ
  ddu : ℝ→ℝ
  value_cont : ContinuousOn u (Icc 0 1)
  slope_cont : ContinuousOn du (Icc 0 1)
  first : ∀x∈Ioo (0:ℝ) 1,HasDerivAt u (du x) x
  second : ∀x∈Ioo (0:ℝ) 1,HasDerivAt du (ddu x) x
  equation : ∀x∈Ioo (0:ℝ) 1,besselOp ell K x (u x) (du x) (ddu x)=0
  centrifugal_integrable : IntervalIntegrable (fun x : ℝ ↦ u x^2/x) volume 0 1

def waveNorm {ell K} (U : RegularBessel ell K) : ℝ :=
  ∫ x in (0:ℝ)..1,x*(U.u x)^2

def radialEnergy {ell K} (U : RegularBessel ell K) : ℝ :=
  ∫ x in (0:ℝ)..1,x*(U.du x)^2

def angularEnergy {ell K} (U : RegularBessel ell K) : ℝ :=
  ∫ x in (0:ℝ)..1,((ell:ℝ)+2)^2*(U.u x^2/x)

theorem norm_integrable {ell K} (U : RegularBessel ell K) :
    IntervalIntegrable (fun x : ℝ ↦ x*(U.u x)^2) volume 0 1 :=
  (continuous_id.continuousOn.mul (U.value_cont.pow 2)).intervalIntegrable_of_Icc zero_le_one

theorem radial_integrable {ell K} (U : RegularBessel ell K) :
    IntervalIntegrable (fun x : ℝ ↦ x*(U.du x)^2) volume 0 1 :=
  (continuous_id.continuousOn.mul (U.slope_cont.pow 2)).intervalIntegrable_of_Icc zero_le_one

theorem angular_integrable {ell K} (U : RegularBessel ell K) :
    IntervalIntegrable (fun x : ℝ ↦ ((ell:ℝ)+2)^2*(U.u x^2/x)) volume 0 1 :=
  U.centrifugal_integrable.const_mul _

theorem waveNorm_nonneg {ell K} (U : RegularBessel ell K) : 0 ≤ waveNorm U := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx;positivity [hx.1]

theorem radialEnergy_nonneg {ell K} (U : RegularBessel ell K) : 0 ≤ radialEnergy U := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx;positivity [hx.1]

theorem waveNorm_pos {ell K} (U : RegularBessel ell K)
    (nonzero : ∃ x ∈ Ioo (0:ℝ) 1, U.u x≠0) : 0 < waveNorm U := by
  apply intervalIntegral.integral_pos zero_lt_one
    (continuous_id.continuousOn.mul (U.value_cont.pow 2))
  · intro x hx;exact mul_nonneg hx.1.le (sq_nonneg _)
  · obtain ⟨x,hx,hn⟩ := nonzero
    exact ⟨x,Ioo_subset_Icc_self hx,mul_pos hx.1 (sq_pos_of_ne_zero hn)⟩

theorem angular_lower {ell K} (U : RegularBessel ell K) :
    ((ell:ℝ)+2)^2*waveNorm U ≤ angularEnergy U := by
  unfold waveNorm angularEnergy
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((norm_integrable U).const_mul _) (angular_integrable U)
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (le_div_iff₀ hx.1).mpr
  have P:x^2 ≤ 1:=by nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)]
  nlinarith [mul_le_mul_of_nonneg_left P (sq_nonneg (U.u x))]

/-- Literal derivative of the radial Wronskian boundary term. -/
theorem energy_jet {ell K} (U : RegularBessel ell K) {x:ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun t ↦ t*U.u t*U.du t)
      (x*U.du x^2+((ell:ℝ)+2)^2*(U.u x^2/x)-K*(x*U.u x^2)) x := by
  have H := ((hasDerivAt_id x).mul (U.first x hx)).mul (U.second x hx)
  apply H.congr_deriv
  have E:=U.equation x hx
  unfold besselOp at E
  simp only [id_eq,Pi.mul_apply]
  field_simp [hx.1.ne']
  linear_combination U.u x*E

theorem energy_identity {ell K} (U : RegularBessel ell K) :
    radialEnergy U+angularEnergy U-K*waveNorm U = U.u 1*U.du 1 := by
  have C : ContinuousOn (fun t : ℝ ↦ t*U.u t*U.du t) (Icc 0 1) :=
    (continuous_id.continuousOn.mul U.value_cont).mul U.slope_cont
  have I := ((radial_integrable U).add (angular_integrable U)).sub
    ((norm_integrable U).const_mul K)
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C
    (fun x hx ↦ energy_jet U hx) I
  have H := intervalIntegral.integral_sub ((radial_integrable U).add (angular_integrable U))
    ((norm_integrable U).const_mul K)
  rw [H,intervalIntegral.integral_add (radial_integrable U) (angular_integrable U),
    intervalIntegral.integral_const_mul] at E
  simpa [radialEnergy,angularEnergy,waveNorm] using E

/-- Both physical patches contribute positive norm. Field/flux matching
makes the actual boundary terms cancel. No near-shell approximation. -/
theorem shell_gap_dimless {ell K} (U V : RegularBessel ell K)
    (matching : U.u 1=V.u 1 ∧ U.du 1+V.du 1=0)
    (nonzero : (∃ x∈Ioo (0:ℝ) 1,U.u x≠0) ∨ (∃ x∈Ioo (0:ℝ) 1,V.u x≠0)) :
    ((ell:ℝ)+2)^2 ≤ K := by
  have NP : 0 < waveNorm U+waveNorm V := by
    rcases nonzero with h|h
    · exact add_pos_of_pos_of_nonneg (waveNorm_pos U h) (waveNorm_nonneg V)
    · exact add_pos_of_nonneg_of_pos (waveNorm_nonneg U) (waveNorm_pos V h)
  have Z : U.u 1*U.du 1+V.u 1*V.du 1=0 := by
    rw [matching.1,←mul_add,matching.2,mul_zero]
  have E := congrArg₂ (·+·) (energy_identity U) (energy_identity V)
  rw [Z] at E
  have H : ((ell:ℝ)+2)^2*(waveNorm U+waveNorm V) ≤ K*(waveNorm U+waveNorm V) := by
    nlinarith only [E,angular_lower U,angular_lower V,radialEnergy_nonneg U,radialEnergy_nonneg V]
  exact le_of_mul_le_mul_right H NP

/-- Physical mass squared gap for the genuine continuum uniform shell
radial wave. Negative and zero mass-squared modes are excluded in the
stated regular separated class, not the full IIB fluctuation spectrum. -/
theorem shell_physical_gap {Q R m2 : ℝ} (Qp : 0 < Q) (Rp : 0 < R) {ell:ℕ}
    (U V : RegularBessel ell (spectralK Q R m2))
    (matching : insideProfile R U.u R=exteriorProfile R V.u R ∧
      R^5*insideSlope R U.u U.du R=R^5*exteriorSlope R V.u V.du R)
    (nonzero : (∃ x∈Ioo (0:ℝ) 1,U.u x≠0) ∨ (∃ x∈Ioo (0:ℝ) 1,V.u x≠0)) :
    ((ell:ℝ)+2)^2*R^2/Q ≤ m2 ∧ 0 < m2 := by
  have K := shell_gap_dimless U V ((physical_matching Rp _ _ _ _).mp matching) nonzero
  unfold spectralK at K
  have H : ((ell:ℝ)+2)^2*R^2/Q ≤ m2 := by
    apply (div_le_iff₀ Qp).mpr
    exact (le_div_iff₀ (pow_pos Rp 2)).mp K |>.trans (by ring_nf;exact le_rfl)
  exact ⟨H,(by positivity : 0<((ell:ℝ)+2)^2*R^2/Q).trans_le H⟩

#print axioms energy_jet
#print axioms energy_identity
#print axioms shell_physical_gap
end AdS5CFT4.Moduli.UniformShell
