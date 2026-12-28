import AdS5CFT4.Perturbative.BDSAveragedLieb

/-! The undressed BDS continuum solution is unique in the actual
continuous L¹ class; no positivity ansatz is needed for uniqueness.
Only the fixed translation-invariant Cauchy resolvent is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BDSBare
open Real Complex MeasureTheory Set Filter
open scoped FourierTransform
open AdS4CFT3.MellinContactDoubleFourier
open XXX.HalfFilled

theorem bareDensity_cont(g:ℝ):Continuous (bareDensity g):=by
  unfold bareDensity average
  apply Continuous.const_mul
  apply continuous_of_dominated (bound:=fun _ :ℝ=>1/2)
  · intro u
    exact (halfProfile_cont.comp (by unfold shift;fun_prop)).aestronglyMeasurable
  · intro u
    exact ae_of_all _ (fun θ=>profile_bound _)
  · exact integrable_const _
  · exact ae_of_all _ (fun θ=>halfProfile_cont.comp (continuous_id.sub continuous_const))

theorem bare_complex_solves(g:ℝ):
    lieb (fun u=>(bareDensity g u:ℂ))=fun u=>(bareSource g u:ℂ):=by
  funext u
  change (bareDensity g u:ℂ)+conv 1 (fun u=>(bareDensity g u:ℂ)) u=_
  have E:(conv 1 (fun u=>(bareDensity g u:ℂ)) u)=
    (convR cauchyTwo (bareDensity g) u:ℂ):=by
    rw [conv_read]
    unfold convR
    rw [←integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ (fun t=>by unfold XXX.HalfFilled.cauchy cauchyTwo;push_cast;ring)
  rw [E,←Complex.ofReal_add,actual_bare_lieb]

theorem bareSolution_unique(g:ℝ){f:ℝ→ℂ}(C:Continuous f)(F:Integrable f)
    (H:lieb f=fun u=>(bareSource g u:ℂ)):
    f=fun u=>(bareDensity g u:ℂ):=by
  let ρ:ℝ→ℂ:=fun u=>(bareDensity g u:ℂ)
  have R:Integrable ρ:=(bareDensity_L1 g).ofReal
  have V:Continuous ρ:=Complex.continuous_ofReal.comp (bareDensity_cont g)
  have E:𝓕 f=𝓕 ρ:=by
    funext ξ
    have A:=lieb_transform F ξ
    have B:=lieb_transform R ξ
    rw [H] at A
    rw [show lieb ρ=fun u=>(bareSource g u:ℂ) from bare_complex_solves g] at B
    have N:1+decay 1 ξ≠0:=by
      unfold decay
      exact_mod_cast (show 1+Real.exp (-2*π*1*|ξ|)≠0 by positivity)
    exact mul_left_cancel₀ N (A.symm.trans B)
  have Z:𝓕 (f-ρ)=0:=by
    funext ξ
    rw [formula]
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub (phase_L1 F ξ) (phase_L1 R ξ),←formula,←formula,congrFun E ξ,sub_self]
    rfl
  have T:= (C.sub V).fourierInv_fourier_eq (F.sub R) (Z.symm ▸ integrable_zero _ _ _)
  rw [Z] at T
  apply sub_eq_zero.mp
  rw [←T]
  funext u
  rw [Real.fourierInv_eq_fourier_neg,formula]
  simp

#print axioms bareDensity_cont
#print axioms bareSolution_unique
end AdS5CFT4.Perturbative.BDSBare
