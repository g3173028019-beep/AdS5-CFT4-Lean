import AdS5CFT4.Perturbative.QSCGluingMeasuredQuadratic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.DenselyOrdered

/-! Exact analytic elimination of the unknown complex
constant in both continuum gluing relations. A zero
integrated residual is the true pointwise equality on
the entire physical closed cut (not just sampled data). -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Gluing
open Complex Set Filter MeasureTheory
open scoped ComplexConjugate

def optimalAlpha(g:ℝ)(f₁ b₁ f₂ b₂:ℝ→ℂ):ℂ:=
  gluingB g f₁ b₁ f₂ b₂/(gluingC g b₁ b₂:ℂ)

theorem complete_square_scalar(A:ℝ)(B:ℂ)(C:ℝ)(H:0<C)(a:ℂ):
    A+normSq a*C-2*(conj a*B).re=
      (A+normSq (B/(C:ℂ))*C-2*(conj (B/(C:ℂ))*B).re)+C*normSq (a-B/(C:ℂ)):=by
  let q:=B/(C:ℂ)
  have X:(C:ℂ)*q=B:=by unfold q;field_simp [Complex.ofReal_ne_zero.mpr H.ne']
  change A+normSq a*C-2*(conj a*B).re=
    (A+normSq q*C-2*(conj q*B).re)+C*normSq (a-q)
  rw [←X]
  simp only [normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem gluing_exact_minimum(g:ℝ)(f₁ b₁ f₂ b₂:ℝ→ℂ)
    (F₁:Continuous f₁)(B₁:Continuous b₁)(F₂:Continuous f₂)(B₂:Continuous b₂)
    (H:0<gluingC g b₁ b₂)(a:ℂ):
    gluingLoss g f₁ b₁ f₂ b₂ a=
      gluingLoss g f₁ b₁ f₂ b₂ (optimalAlpha g f₁ b₁ f₂ b₂)+
        gluingC g b₁ b₂*normSq (a-optimalAlpha g f₁ b₁ f₂ b₂):=by
  rw [gluingLoss_quad g _ _ _ _ F₁ B₁ F₂ B₂ a,
    gluingLoss_quad g _ _ _ _ F₁ B₁ F₂ B₂ (optimalAlpha g _ _ _ _)]
  exact complete_square_scalar _ _ _ H a

theorem gluing_strict_minimum(g:ℝ)(f₁ b₁ f₂ b₂:ℝ→ℂ)
    (F₁:Continuous f₁)(B₁:Continuous b₁)(F₂:Continuous f₂)(B₂:Continuous b₂)
    (H:0<gluingC g b₁ b₂)(a:ℂ)(N:a≠optimalAlpha g f₁ b₁ f₂ b₂):
    gluingLoss g f₁ b₁ f₂ b₂ (optimalAlpha g f₁ b₁ f₂ b₂)<gluingLoss g f₁ b₁ f₂ b₂ a:=by
  rw [gluing_exact_minimum g _ _ _ _ F₁ B₁ F₂ B₂ H a]
  exact lt_add_of_pos_right _ (mul_pos H (normSq_pos.mpr (sub_ne_zero.mpr N)))

theorem energy_zero_iff(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:Continuous f):
    energy g f=0 ↔ ∀t∈cutInterval g,f t=0:=by
  constructor
  · intro E
    have A: (fun t=>normSq (f t))=ᵐ[volume.restrict (cutInterval g)] 0:=
      (integral_eq_zero_iff_of_nonneg (fun t=>normSq_nonneg (f t)) (energy_integrable g f F)).mp E
    have B:f=ᵐ[volume.restrict (cutInterval g)] 0:=A.mono (fun t H=>normSq_eq_zero.mp H)
    have S:cutInterval g⊆closure (interior (cutInterval g)):=by
      unfold cutInterval
      rw [closure_interior_Icc (by linarith : -2*g≠2*g)]
    exact Measure.eqOn_of_ae_eq B F.continuousOn continuous_zero.continuousOn S
  · intro H
    unfold energy
    have K:EqOn (fun t:ℝ=>normSq (f t)) (fun _=>0) (cutInterval g):=by
      intro t T
      change normSq (f t)=0
      simp [H t T]
    have M:MeasurableSet (cutInterval g):=measurableSet_Icc
    rw [setIntegral_congr_fun M K,integral_zero]

theorem gluing_zero_iff(g:ℝ)(G:0<g)(f₁ b₁ f₂ b₂:ℝ→ℂ)
    (F₁:Continuous f₁)(B₁:Continuous b₁)(F₂:Continuous f₂)(B₂:Continuous b₂)(a:ℂ):
    gluingLoss g f₁ b₁ f₂ b₂ a=0↔
      ∀t∈cutInterval g,f₁ t=a*b₁ t ∧ f₂ t=a*b₂ t:=by
  have H₁:=energy_zero_iff g G (fun t=>f₁ t-a*b₁ t) (F₁.sub (continuous_const.mul B₁))
  have H₂:=energy_zero_iff g G (fun t=>f₂ t-a*b₂ t) (F₂.sub (continuous_const.mul B₂))
  constructor
  · intro H t T
    unfold gluingLoss at H
    have N1:=energy_nonneg g (fun t=>f₁ t-a*b₁ t)
    have N2:=energy_nonneg g (fun t=>f₂ t-a*b₂ t)
    exact ⟨sub_eq_zero.mp (H₁.mp (by linarith) t T),sub_eq_zero.mp (H₂.mp (by linarith) t T)⟩
  · intro H
    unfold gluingLoss
    rw [H₁.mpr (fun t T=>sub_eq_zero.mpr (H t T).1),H₂.mpr (fun t T=>sub_eq_zero.mpr (H t T).2),add_zero]

#print axioms gluing_exact_minimum
#print axioms energy_zero_iff
#print axioms gluing_zero_iff
end AdS5CFT4.Perturbative.QSC.Gluing
