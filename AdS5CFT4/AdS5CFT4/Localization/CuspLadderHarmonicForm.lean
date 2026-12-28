import AdS5CFT4.Localization.CuspLadderHarmonicCalibrator
import AdS5CFT4.Localization.CuspLadderGlobalForm
import AdS5CFT4.Perturbative.CuspLadderGaussianTrial
/-! Global bounded test Riccati slope integrates against every
original whole-line Trial. Its actual total derivative has zero
boundary term at infinity; no compact-support restriction on
the normalized physical state. The calibration gives a uniform
O(1) lower counterpart to the exact Gaussian upper bound. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderHarmonic
open Perturbative.CuspLadder
open LadderFinite (trial_square_zero_top trial_square_zero_bot)

def flux(κ φ:ℝ)(T:Trial)(x:ℝ):ℝ:=q κ φ x*T.f x^2
def fluxD(κ φ:ℝ)(T:Trial)(x:ℝ):ℝ:=qD κ φ x*T.f x^2+2*q κ φ x*(T.f x*T.v x)

lemma flux_jet{φ:ℝ}(P:-1<Real.cos φ)(κ:ℝ)(T:Trial)(x:ℝ):HasDerivAt (flux κ φ T) (fluxD κ φ T x) x:=by
  unfold flux fluxD
  convert (q_jet P κ x).mul ((T.jet x).pow 2) using 1
  simp only [Pi.pow_apply]
  ring

lemma fluxD_L1{φ:ℝ}(P:-1<Real.cos φ)(κ:ℝ)(T:Trial):Integrable (fluxD κ φ T):=by
  have F:Continuous T.f:=continuous_iff_continuousAt.mpr (fun x=>(T.jet x).continuousAt)
  have O:Continuous (q κ φ):=continuous_iff_continuousAt.mpr (fun x=>(q_jet P κ x).continuousAt)
  have A:Integrable (fun x=>qD κ φ x*T.f x^2):=by
    apply (T.norm_L1.const_mul (Real.sqrt κ*Real.sqrt (curv φ))).mono'
      (((qD_cont P κ).mul (F.pow 2)).aestronglyMeasurable)
    exact ae_of_all _ (fun x=>by
      change |qD κ φ x*T.f x^2|≤_
      rw [abs_mul (qD κ φ x),abs_of_nonneg (sq_nonneg (T.f x))]
      exact mul_le_mul_of_nonneg_right (qD_abs P κ x) (sq_nonneg _))
  have C:=trial_cross_L1 T
  have B:Integrable (fun x=>2*q κ φ x*(T.f x*T.v x)):=by
    apply (C.abs.const_mul (2*(Real.sqrt κ*Real.sqrt (peak φ)))).mono'
      (((O.const_mul 2).aestronglyMeasurable).mul C.aestronglyMeasurable)
    exact ae_of_all _ (fun x=>by
      change |2*q κ φ x*(T.f x*T.v x)|≤_
      rw [abs_mul (2*q κ φ x),abs_mul (2:ℝ),abs_of_pos (by norm_num:0<(2:ℝ))]
      have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q_abs P κ x) (by norm_num:0≤(2:ℝ))) (abs_nonneg (T.f x*T.v x))
      exact H)
  exact A.add B

lemma flux_tends_zero{φ:ℝ}(P:-1<Real.cos φ)(κ:ℝ)(T:Trial){l:Filter ℝ}
    (H:Tendsto (fun x=>T.f x^2) l (𝓝 0)):Tendsto (flux κ φ T) l (𝓝 0):=by
  apply squeeze_zero_norm' _ (by simpa using H.const_mul (Real.sqrt κ*Real.sqrt (peak φ)))
  exact Eventually.of_forall (fun x=>by rw [flux,Real.norm_eq_abs,abs_mul (q κ φ x),abs_of_nonneg (sq_nonneg (T.f x))];exact mul_le_mul_of_nonneg_right (q_abs P κ x) (sq_nonneg _))

theorem flux_mass_zero{φ:ℝ}(P:-1<Real.cos φ)(κ:ℝ)(T:Trial):(∫x,fluxD κ φ T x)=0:=by
  have I:=fluxD_L1 P κ T
  have B:(∫x in Iic 0,fluxD κ φ T x)=flux κ φ T 0:=by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _=>flux_jet P κ T x) I.integrableOn (flux_tends_zero P κ T (trial_square_zero_bot T)),sub_zero]
  have A:(∫x in Ioi 0,fluxD κ φ T x)= -flux κ φ T 0:=by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>flux_jet P κ T x) I.integrableOn (flux_tends_zero P κ T (trial_square_zero_top T)),zero_sub]
  rw [←setIntegral_univ,←Iic_union_Ioi (a:=(0:ℝ)),setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi I.integrableOn I.integrableOn,B,A,add_neg_cancel]

lemma dip_L1{φ:ℝ}(P:-1<Real.cos φ)(T:Trial):Integrable (fun x=>dip φ x*T.f x^2):=by
  unfold dip
  convert (T.norm_L1.const_mul (peak φ)).sub (actual_potential_L1 P T) using 1
  funext x;change (peak φ-shape φ x)*T.f x^2=peak φ*T.f x^2-shape φ x*T.f x^2;ring

lemma actual_calibrated_rayleigh{κ φ:ℝ}(K:0<κ)(P:-1<Real.cos φ)(T:Trial):
    Real.sqrt κ*Real.sqrt (curv φ)-err φ≤rayleigh κ φ T+κ*peak φ:=by
  let C:=Real.sqrt κ*Real.sqrt (curv φ)-err φ
  have J(x:ℝ):C*T.f x^2≤T.v x^2+κ*(dip φ x*T.f x^2)+fluxD κ φ T x:=by
    have H:=mul_le_mul_of_nonneg_right (global_calibration K P x) (sq_nonneg (T.f x))
    change C*T.f x^2≤_ at H
    unfold fluxD
    nlinarith only [H,sq_nonneg (T.v x+q κ φ x*T.f x)]
  have E:=integral_mono (T.norm_L1.const_mul C) ((T.kinetic_L1.add ((dip_L1 P T).const_mul κ)).add (fluxD_L1 P κ T)) J
  simp only [Pi.add_apply,Pi.sub_apply] at E
  have E1:=integral_add (T.kinetic_L1.add ((dip_L1 P T).const_mul κ)) (fluxD_L1 P κ T)
  have E2:=integral_add T.kinetic_L1 ((dip_L1 P T).const_mul κ)
  simp only [Pi.add_apply] at E1 E2
  rw [E1,E2,flux_mass_zero P κ T,add_zero,integral_const_mul] at E
  unfold dip at E
  simp_rw [sub_mul] at E
  rw [integral_const_mul κ] at E
  rw [integral_sub (T.norm_L1.const_mul (peak φ)) (actual_potential_L1 P T),integral_const_mul] at E
  change C*trialNorm T≤(∫x,T.v x^2)+κ*(peak φ*trialNorm T-(∫x,shape φ x*T.f x^2)) at E
  have H:(rayleigh κ φ T+κ*peak φ)*trialNorm T=
      (∫x,T.v x^2)+κ*(peak φ*trialNorm T-(∫x,shape φ x*T.f x^2)):=by unfold rayleigh kinetic potential;have N:trialNorm T≠0:=T.norm_pos.ne';field_simp [N] <;>ring
  rw [←H] at E
  by_contra! F
  exact (not_lt_of_ge E) (mul_lt_mul_of_pos_right F T.norm_pos)

theorem actual_harmonic_lower{κ φ:ℝ}(K:0<κ)(P:-1<Real.cos φ):
    Real.sqrt κ*Real.sqrt (curv φ)-err φ≤groundEnergy κ φ+κ*peak φ:=by
  have H:Real.sqrt κ*Real.sqrt (curv φ)-err φ-κ*peak φ≤groundEnergy κ φ:=by
    unfold groundEnergy
    let T:=gaussianTrial (by norm_num:0<(1:ℝ))
    have H0:(Set.range (rayleigh κ φ)).Nonempty:=⟨rayleigh κ φ T,T,rfl⟩
    apply le_csInf H0
    rintro _ ⟨F,rfl⟩
    linarith [actual_calibrated_rayleigh K P F]
  linarith

#print axioms flux_mass_zero
#print axioms actual_harmonic_lower
end AdS5CFT4.Localization.LadderHarmonic
