import AdS5CFT4.Gauge.KKScalarRoundSlice
import AdS5CFT4.Gauge.KKScalarRoundFourthMoment
import AdS5CFT4.Moduli.D3Newton
/-! Actual angular integral of the selected one-spacelike-
normal, metric-only ADM scalar kinetic term at T=I. Original
slice inverse, extrinsic curvature and both true angular
moments are supplied independently. The standard Gauss-Codazzi
EH representative differs by a normal total derivative.
No RR five-form contribution asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli Real Matrix MeasureTheory Set
open scoped BigOperators Matrix
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs
    (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))
abbrev GFour:=Matrix (Fin 4) (Fin 4) ℝ
abbrev AngularFrame:=Matrix I (Fin 5) ℝ

def localRoundADM(X:Mat)(ω:FiveSphere):ℝ:=
    (-(X*X).trace+2*delta (X*X) (fluxPoint ω)-2*(roundQ X ω)^2)/4

theorem actual_round_second_moment(X:Mat)(hx:Xᵀ=X):
    (∫ω:FiveSphere,delta (X*X) (fluxPoint ω) ∂sphereMeasure)=π^3*(X*X).trace/6:=by
  have S:(X*X)ᵀ=X*X:=by rw [Matrix.transpose_mul,hx]
  have J:=actual_angular_tensor_moment (1:Mat) (X*X) (by simp) S identity_positive
  simpa [identity_delta,inv_one,one_mul,Matrix.det_one] using J

theorem actual_round_ADM_integrated(X:Mat)(hx:Xᵀ=X)(tr:X.trace=0):
    (∫ω:FiveSphere,localRoundADM X ω ∂sphereMeasure)=-(3/16)*π^3*(X*X).trace:=by
  obtain ⟨m,M,hm,hM,lo,hi⟩:=actual_warp_bounds (1:Mat) (X*X) identity_positive
  obtain ⟨m',M',hm',hM',lo',hi'⟩:=actual_warp_bounds (1:Mat) X identity_positive
  have Q:Integrable (fun ω:FiveSphere=>delta (X*X) (fluxPoint ω)) sphereMeasure:=by
    apply (integrable_const M).mono' (angular_delta_cont (X*X)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω=>by simpa [Real.norm_eq_abs] using hi ω
  have W:Integrable (fun ω:FiveSphere=>(roundQ X ω)^2) sphereMeasure:=by
    apply (integrable_const (M'^2)).mono' ((angular_delta_cont X).pow 2).aestronglyMeasurable
    filter_upwards with ω
    change ‖(roundQ X ω)^2‖≤M'^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hi' ω) _
  have A:Integrable (fun _:FiveSphere=> -(X*X).trace) sphereMeasure:=integrable_const _
  have J1:(∫ω:FiveSphere,-(X*X).trace+2*delta (X*X) (fluxPoint ω)-2*(roundQ X ω)^2 ∂sphereMeasure)=
      (∫ω:FiveSphere,-(X*X).trace+2*delta (X*X) (fluxPoint ω) ∂sphereMeasure)-
      ∫ω:FiveSphere,2*(roundQ X ω)^2 ∂sphereMeasure:=
    integral_sub (A.add (Q.const_mul 2)) (W.const_mul 2)
  have J2:(∫ω:FiveSphere,-(X*X).trace+2*delta (X*X) (fluxPoint ω) ∂sphereMeasure)=
      (∫_:FiveSphere,-(X*X).trace ∂sphereMeasure)+
      ∫ω:FiveSphere,2*delta (X*X) (fluxPoint ω) ∂sphereMeasure:=
    integral_add A (Q.const_mul 2)
  unfold localRoundADM
  rw [integral_div,J1,J2,integral_const_mul,integral_const_mul,
    integral_const,smul_eq_mul,fiveSphere_area,actual_round_second_moment X hx,
    actual_round_fourth_moment X hx tr]
  ring

theorem actual_round_normal_volume(G:GFour){L:ℝ}(hL:0<L):
    sqrt |(normalBlock 1 (roundSlice (κ:=Fin 5) G L)).det|=L^5*sqrt |G.det|:=by
  have id:normalCell 1=1:=by
    ext i j
    have hi:i=(0:Fin 1):=Subsingleton.elim _ _
    have hj:j=(0:Fin 1):=Subsingleton.elim _ _
    subst i;subst j
    simp [normalCell,Matrix.one_apply]
  unfold normalBlock roundSlice
  rw [Matrix.det_fromBlocks_zero₁₂,id,Matrix.det_one,one_mul,
    Matrix.det_fromBlocks_zero₁₂,Matrix.det_smul,Matrix.det_one,mul_one]
  simp only [Fintype.card_fin]
  rw [show (L^2)^5=L^10 by ring,abs_mul,abs_of_nonneg (pow_nonneg hL.le _),
    sqrt_mul (abs_nonneg _),show L^10=(L^5)^2 by ring,sqrt_sq (pow_nonneg hL.le _)]
  ring

def rawRoundADMDensity(G:GFour)(L G10:ℝ)(X:Mat)(ω:FiveSphere)(V:AngularFrame):ℝ:=
    sqrt |(normalBlock 1 (roundSlice (κ:=Fin 5) G L)).det| /(16*π*G10)*
      normalADM 1 (qWarp X (fluxPoint ω)/2)
        (roundSlice G L) (roundSliceD G L X (fluxPoint ω) V)

theorem actual_round_ADM_density(G:GFour)(hG:G.det≠0)(hg:Gᵀ=G){L:ℝ}(hL:0<L)(G10:ℝ)
    (X:Mat)(hx:Xᵀ=X)(tr:X.trace=0)(ω:FiveSphere)(V:AngularFrame)
    (ortho:Vᵀ*V=1)(proj:V*Vᵀ=1-vecMulVec (fluxPoint ω) (fluxPoint ω))(tan:Vᵀ*ᵥfluxPoint ω=0):
    rawRoundADMDensity G L G10 X ω V=L^5*sqrt |G.det| /(16*π*G10)*localRoundADM X ω:=by
  unfold rawRoundADMDensity
  rw [actual_round_normal_volume G hL,
    actual_round_normal_metric_kinetic G hG hg hL X hx tr (fluxPoint ω)
      (actual_fluxPoint_unit ω) V ortho proj tan (by simp [I]) (by simp)]
  rfl

theorem actual_round_metric_only_scalar_kinetic {L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)
    (red:EHZeroModeMatches L G10 G5)(G:GFour)(hG:G.det≠0)(hg:Gᵀ=G)
    (X:Mat)(hx:Xᵀ=X)(tr:X.trace=0)(V:FiveSphere→AngularFrame)
    (ortho:∀ω,(V ω)ᵀ*V ω=1)
    (proj:∀ω,V ω*(V ω)ᵀ=1-vecMulVec (fluxPoint ω) (fluxPoint ω))
    (tan:∀ω,(V ω)ᵀ*ᵥfluxPoint ω=0):
    (∫ω:FiveSphere,rawRoundADMDensity G L G10 X ω (V ω) ∂sphereMeasure)=
      -(3/16)*sqrt |G.det| /(16*π*G5)*(X*X).trace:=by
  have E:(fun ω=>rawRoundADMDensity G L G10 X ω (V ω))=
      fun ω=>L^5*sqrt |G.det| /(16*π*G10)*localRoundADM X ω:=by
    funext ω
    exact actual_round_ADM_density G hG hg hL G10 X hx tr ω (V ω) (ortho ω) (proj ω) (tan ω)
  rw [E,integral_const_mul,actual_round_ADM_integrated X hx tr,
    (EHZeroMode_iff_newton hL h10 h5).mp red]
  field_simp [pi_ne_zero,hL.ne',h10.ne']
  <;>ring
#print axioms actual_round_ADM_integrated
#print axioms actual_round_ADM_density
#print axioms actual_round_metric_only_scalar_kinetic
end AdS5CFT4.Gauge.KKNonAbelian
