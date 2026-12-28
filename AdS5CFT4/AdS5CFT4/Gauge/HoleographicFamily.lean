import AdS5CFT4.Gauge.HoleographicArea
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Actual first variation of a two-parameter strip surface family.
The worldline parameter t has fixed interval [0,1] even when
physical endpoints move. Both mixed derivatives are real
derivative facts. Integrating the true area derivative (with a
local integrable domination input) gives a true endpoint
Hamilton-Jacobi formula on any regular EL family. -/
noncomputable section
namespace AdS5CFT4.Gauge.Holeography
open Real Filter Set MeasureTheory
open scoped Topology
structure Family where
  warp : ℝ→ℝ
  warpD : ℝ→ℝ
  X : ℝ→ℝ→ℝ
  R : ℝ→ℝ→ℝ
  Vx : ℝ→ℝ→ℝ
  Vr : ℝ→ℝ→ℝ
  Dx : ℝ→ℝ→ℝ
  Dr : ℝ→ℝ→ℝ
  Mx : ℝ→ℝ→ℝ
  Mr : ℝ→ℝ→ℝ
  warp_jet : ∀r,HasDerivAt warp (warpD r) r
  Xt : ∀q t,HasDerivAt (X q) (Vx q t) t
  Rt : ∀q t,HasDerivAt (R q) (Vr q t) t
  Xq : ∀q t,HasDerivAt (fun s=>X s t) (Dx q t) q
  Rq : ∀q t,HasDerivAt (fun s=>R s t) (Dr q t) q
  Mxt : ∀q t,HasDerivAt (Dx q) (Mx q t) t
  Mrt : ∀q t,HasDerivAt (Dr q) (Mr q t) t
  Mxq : ∀q t,HasDerivAt (fun s=>Vx s t) (Mx q t) q
  Mrq : ∀q t,HasDerivAt (fun s=>Vr s t) (Mr q t) q
  regular : ∀q t,0<speed (warp (R q t)) (Vx q t) (Vr q t)
namespace Family

def density(S:Family)(q t:ℝ):ℝ:=area (S.warp (S.R q t)) (S.Vx q t) (S.Vr q t)
def P(S:Family)(q t:ℝ):ℝ:=px (S.warp (S.R q t)) (S.Vx q t) (S.Vr q t)
def Q(S:Family)(q t:ℝ):ℝ:=pr (S.warp (S.R q t)) (S.Vx q t) (S.Vr q t)
def F(S:Family)(q t:ℝ):ℝ:=pa (S.warp (S.R q t)) (S.Vx q t) (S.Vr q t)*S.warpD (S.R q t)
def rate(S:Family)(q t:ℝ):ℝ:=S.F q t*S.Dr q t+S.P q t*S.Mx q t+S.Q q t*S.Mr q t
def current(S:Family)(q t:ℝ):ℝ:=S.P q t*S.Dx q t+S.Q q t*S.Dr q t
def action(S:Family)(q:ℝ):ℝ:=∫t in (0:ℝ)..1,S.density q t

theorem actual_original_density(S:Family)(q t:ℝ):
    S.density q t=sqrt ((gram (S.warp (S.R q t)) (deriv (S.X q) t) (deriv (S.R q) t)).det):=by
  rw [(S.Xt q t).deriv,(S.Rt q t).deriv,true_area_measure];rfl

theorem actual_parameter_jet(S:Family)(q t:ℝ):HasDerivAt (fun s=>S.density s t) (S.rate q t) q:=by
  have W:HasDerivAt (fun s=>S.warp (S.R s t)) (S.warpD (S.R q t)*S.Dr q t) q:=
    (S.warp_jet (S.R q t)).comp q (S.Rq q t)
  apply (true_directional_area W (S.Mxq q t) (S.Mrq q t) (S.regular q t)).congr_deriv
  unfold rate F P Q;ring

/-- EL here is the actual two canonical momentum equations for the
specified Nambu area. Not a claim all boundary regions possess a
smooth family of extremals. -/
def IsExtremal(S:Family)(q:ℝ):Prop:=
  ∀t∈Icc (0:ℝ) 1,HasDerivAt (S.P q) 0 t∧HasDerivAt (S.Q q) (S.F q t) t

theorem actual_current_jet(S:Family)(q t:ℝ)(EL:S.IsExtremal q)(h:t∈Icc (0:ℝ) 1):
    HasDerivAt (S.current q) (S.rate q t) t:=by
  obtain ⟨P0,Q0⟩:=EL t h
  unfold current
  apply ((P0.mul (S.Mxt q t)).add (Q0.mul (S.Mrt q t))).congr_deriv
  unfold rate;ring

structure Tame(S:Family)(q:ℝ) where
  neighborhood : Set ℝ
  openAt : neighborhood∈𝓝 q
  bound : ℝ→ℝ
  measured : ∀ᶠ y in 𝓝 q,AEStronglyMeasurable (S.density y) (volume.restrict (Ioc (0:ℝ) 1))
  base : IntegrableOn (S.density q) (Ioc (0:ℝ) 1)
  rateMeasured : AEStronglyMeasurable (S.rate q) (volume.restrict (Ioc (0:ℝ) 1))
  dominated : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1),∀y∈neighborhood,‖S.rate y t‖≤bound t
  integrable : IntegrableOn bound (Ioc (0:ℝ) 1)

theorem actual_action_variation(S:Family)(q:ℝ)(EL:S.IsExtremal q)(H:S.Tame q):
    HasDerivAt S.action (S.current q 1-S.current q 0) q:=by
  have D:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=S.density) (F':=S.rate) H.openAt H.measured H.base H.rateMeasured H.dominated H.integrable
    (ae_of_all _ fun t y _=>S.actual_parameter_jet y t)
  have I:IntervalIntegrable (S.rate q) volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact D.1
  have F:∫t in (0:ℝ)..1,S.rate q t=S.current q 1-S.current q 0:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=S.current q) ?_ I
    intro t h
    exact S.actual_current_jet q t EL (by simpa [uIcc_of_le zero_le_one] using h)
  rw [←F]
  unfold action
  simpa only [intervalIntegral.integral_of_le zero_le_one] using D.2

theorem actual_cyclic_constant(S:Family)(q:ℝ)(EL:S.IsExtremal q)(t:ℝ)(h:t∈Icc (0:ℝ) 1):
    S.P q t=S.P q 1:=by
  have J:∫y in t..(1:ℝ),(0:ℝ)=S.P q 1-S.P q t:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=S.P q) ?_ intervalIntegrable_const
    intro y hy
    rw [uIcc_of_le h.2] at hy
    exact (EL y ⟨h.1.trans hy.1,hy.2⟩).1
  simp at J;linarith

end Family
#print axioms Family.actual_parameter_jet
#print axioms Family.actual_action_variation
#print axioms Family.actual_cyclic_constant
end AdS5CFT4.Gauge.Holeography
