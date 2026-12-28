import AdS5CFT4.Gauge.MagneticNullEquations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The exact nonlinearly charged null deformation of ANY genuine
neutral magnetic wall with positive smooth P,W. No approximation in
E or h. The construction is by actual measured quadratures (as in
D'Hoker–Kraus), and imposes no unproved global black-hole/UV regularity. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Real MeasureTheory

def rate (Q:Fields) (B r:ℝ):ℝ:=2*B/(sqrt 3*Q.w r)

def J (Q:Fields) (B j0 r:ℝ):ℝ:=j0*exp (∫ t in (0:ℝ)..r,rate Q B t)

def electric (Q:Fields) (B j0 r:ℝ):ℝ:=J Q B j0 r/Q.w r

def Hflux (Q:Fields) (B j0 d0 r:ℝ):ℝ:=
  d0-∫ t in (0:ℝ)..r,Q.w t*(electric Q B j0 t)^2

def hD (Q:Fields) (B j0 d0 r:ℝ):ℝ:=Hflux Q B j0 d0 r/(Q.p r*Q.w r)
def hDD (Q:Fields) (B j0 d0 r:ℝ):ℝ:=
  -(electric Q B j0 r)^2/Q.p r-2*(Q.A r+Q.V r)*hD Q B j0 d0 r

def Hprofile (Q:Fields) (B j0 d0 h0 r:ℝ):ℝ:=
  h0+∫ t in (0:ℝ)..r,hD Q B j0 d0 t

theorem continuous_p (Q:Fields):Continuous Q.p:=continuous_iff_continuousAt.mpr
  fun t=>(Q.dp t).continuousAt
theorem continuous_w (Q:Fields):Continuous Q.w:=continuous_iff_continuousAt.mpr
  fun t=>(Q.dw t).continuousAt

theorem rate_cont (Q:Fields) (B:ℝ):Continuous (rate Q B):=by
  unfold rate
  exact continuous_const.div (continuous_const.mul (continuous_w Q))
    (fun t=>mul_ne_zero (sqrt_ne_zero'.mpr (by norm_num)) (Q.hw t).ne')

theorem primitive_jet {f:ℝ→ℝ} (c:Continuous f) (r:ℝ) :
    HasDerivAt (fun x=>∫ t in (0:ℝ)..x,f t) (f r) r :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem J_jet (Q:Fields) (B j0 r:ℝ) :
    HasDerivAt (J Q B j0) (rate Q B r*J Q B j0 r) r:=by
  apply (((primitive_jet (rate_cont Q B) r).exp).const_mul j0).congr_deriv
  unfold J
  ring

theorem J_cont (Q:Fields) (B j0:ℝ):Continuous (J Q B j0):=
  continuous_iff_continuousAt.mpr fun r=>(J_jet Q B j0 r).continuousAt

theorem electric_cont (Q:Fields) (B j0:ℝ):Continuous (electric Q B j0):=
  (J_cont Q B j0).div (continuous_w Q) (fun t=>(Q.hw t).ne')

theorem actual_J (Q:Fields) (B j0 r:ℝ):Q.w r*electric Q B j0 r=J Q B j0 r:=by
  unfold electric
  field_simp [(Q.hw r).ne']

theorem actual_flux_jet (Q:Fields) (B j0 d0 r:ℝ) :
    HasDerivAt (Hflux Q B j0 d0) (-(Q.w r*(electric Q B j0 r)^2)) r:=by
  have c:Continuous (fun t=>Q.w t*(electric Q B j0 t)^2):=
    (continuous_w Q).mul ((electric_cont Q B j0).pow 2)
  exact (primitive_jet c r).const_sub d0

theorem actual_hD_jet (Q:Fields) (B j0 d0 r:ℝ) :
    HasDerivAt (hD Q B j0 d0) (hDD Q B j0 d0 r) r:=by
  have H:= (actual_flux_jet Q B j0 d0 r).div ((Q.dp r).mul (Q.dw r))
    (mul_ne_zero (Q.hp r).ne' (Q.hw r).ne')
  apply H.congr_deriv
  unfold hDD hD
  simp only [Pi.mul_apply]
  field_simp [(Q.hp r).ne',(Q.hw r).ne']

theorem hD_cont (Q:Fields) (B j0 d0:ℝ):Continuous (hD Q B j0 d0):=
  continuous_iff_continuousAt.mpr fun r=>(actual_hD_jet Q B j0 d0 r).continuousAt

theorem Hprofile_jet (Q:Fields) (B j0 d0 h0 r:ℝ) :
    HasDerivAt (Hprofile Q B j0 d0 h0) (hD Q B j0 d0 r) r:=
  (primitive_jet (hD_cont Q B j0 d0) r).const_add h0

def charged (Q:Fields) (B j0 d0 h0:ℝ):Fields:=
  { Q with
    h:=Hprofile Q B j0 d0 h0
    d:=hD Q B j0 d0
    dd:=hDD Q B j0 d0
    dh:=Hprofile_jet Q B j0 d0 h0
    dD:=actual_hD_jet Q B j0 d0 }

theorem original_charged_family (Q:Fields) (L B j0 d0 h0:ℝ)
    (base:∀r,BaseEq L B (Q.w r) (Q.A r) (Q.V r) (Q.a r) (Q.b r)) (r:ℝ) :
    Einstein (charged Q B j0 d0 h0) L B (electric Q B j0 r) r ∧
    Maxwell (charged Q B j0 d0 h0) B (electric Q B j0) r := by
  rw [original_Einstein,original_Maxwell]
  refine ⟨⟨base r,?_⟩,?_⟩
  · change NullEq (Q.p r) (Q.A r) (Q.V r) (hD Q B j0 d0 r) (hDD Q B j0 d0 r) (electric Q B j0 r)
    unfold NullEq nullD hDD
    field_simp [(Q.hp r).ne']
    ring
  · change deriv (fun t=>Q.w t*electric Q B j0 t) r=2*B/sqrt 3*electric Q B j0 r
    simp_rw [actual_J]
    rw [(J_jet Q B j0 r).deriv]
    unfold rate electric
    ring

theorem J_monotone (Q:Fields) {B j0:ℝ} (hB:0<B) (hj:0<j0) :
    Monotone (J Q B j0) := by
  apply monotone_of_deriv_nonneg
  · exact fun t=>(J_jet Q B j0 t).differentiableAt
  · intro t
    rw [(J_jet Q B j0 t).deriv]
    unfold rate J
    have :=Q.hw t
    positivity

#print axioms actual_hD_jet
#print axioms original_charged_family
#print axioms J_monotone
end AdS5CFT4.Gauge.MagneticNull
