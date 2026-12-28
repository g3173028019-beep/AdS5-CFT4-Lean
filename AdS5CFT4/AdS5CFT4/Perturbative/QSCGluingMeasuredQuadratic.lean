import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! True continuum least-squares integral for the two
selected integer-spin QSC gluing equations. We measure
the original numerator residuals instead of dividing
by a possibly vanishing Q on the short cut. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Gluing
open Complex Set MeasureTheory
open scoped ComplexConjugate

def cutInterval(g:ℝ):Set ℝ:=Icc (-2*g) (2*g)

def energy(g:ℝ)(f:ℝ→ℂ):ℝ:=∫t in cutInterval g,normSq (f t)
def overlap(g:ℝ)(b f:ℝ→ℂ):ℂ:=∫t in cutInterval g,conj (b t)*f t

theorem normSq_residual(x b a:ℂ):
    normSq (x-a*b)=normSq x+normSq a*normSq b-2*(conj a*(conj b*x)).re:=by
  simp only [normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem energy_integrable(g:ℝ)(f:ℝ→ℂ)(F:Continuous f):
    IntegrableOn (fun t=>normSq (f t)) (cutInterval g):=
  (Complex.continuous_normSq.comp F).continuousOn.integrableOn_Icc

theorem overlap_integrable(g:ℝ)(b f:ℝ→ℂ)(B:Continuous b)(F:Continuous f):
    IntegrableOn (fun t=>conj (b t)*f t) (cutInterval g):=
  ((Complex.continuous_conj.comp B).mul F).continuousOn.integrableOn_Icc

theorem energy_nonneg(g:ℝ)(f:ℝ→ℂ):0≤energy g f:=
  integral_nonneg (fun t=>normSq_nonneg _)

theorem energy_residual_quad(g:ℝ)(b f:ℝ→ℂ)(B:Continuous b)(F:Continuous f)(a:ℂ):
    energy g (fun t=>f t-a*b t)=energy g f+normSq a*energy g b-2*(conj a*overlap g b f).re:=by
  have A:=energy_integrable g f F
  have C:IntegrableOn (fun t=>normSq a*normSq (b t)) (cutInterval g):=(energy_integrable g b B).const_mul _
  have Z:IntegrableOn (fun t=>conj a*(conj (b t)*f t)) (cutInterval g):=(overlap_integrable g b f B F).const_mul _
  have X:IntegrableOn (fun t=>2*(conj a*(conj (b t)*f t)).re) (cutInterval g):=(Z.re).const_mul _
  unfold energy overlap
  simp_rw [normSq_residual]
  change (∫ t in cutInterval g, ((fun t=>normSq (f t)) + (fun t=>normSq a*normSq (b t))) t -
      2*(conj a*(conj (b t)*f t)).re)=_
  rw [integral_sub (A.add C) X]
  simp only [Pi.add_apply]
  rw [integral_add A C,integral_const_mul,integral_const_mul]
  have J:(∫ t in cutInterval g,(conj a*(conj (b t)*f t)).re)=(∫ t in cutInterval g,conj a*(conj (b t)*f t)).re:=integral_re Z
  rw [J,integral_const_mul]

def gluingLoss(g:ℝ)(f₁ b₁ f₂ b₂:ℝ→ℂ)(a:ℂ):ℝ:=
  energy g (fun t=>f₁ t-a*b₁ t)+energy g (fun t=>f₂ t-a*b₂ t)

def gluingA(g:ℝ)(f₁ f₂:ℝ→ℂ):ℝ:=energy g f₁+energy g f₂
def gluingC(g:ℝ)(b₁ b₂:ℝ→ℂ):ℝ:=energy g b₁+energy g b₂
def gluingB(g:ℝ)(f₁ b₁ f₂ b₂:ℝ→ℂ):ℂ:=overlap g b₁ f₁+overlap g b₂ f₂

theorem gluingLoss_quad(g:ℝ)(f₁ b₁ f₂ b₂:ℝ→ℂ)(F₁:Continuous f₁)(B₁:Continuous b₁)
    (F₂:Continuous f₂)(B₂:Continuous b₂)(a:ℂ):
    gluingLoss g f₁ b₁ f₂ b₂ a=gluingA g f₁ f₂+normSq a*gluingC g b₁ b₂-
      2*(conj a*gluingB g f₁ b₁ f₂ b₂).re:=by
  unfold gluingLoss gluingA gluingC gluingB
  rw [energy_residual_quad g b₁ f₁ B₁ F₁ a,energy_residual_quad g b₂ f₂ B₂ F₂ a]
  rw [show conj a * (overlap g b₁ f₁+overlap g b₂ f₂)=conj a*overlap g b₁ f₁+conj a*overlap g b₂ f₂ by ring,Complex.add_re]
  ring

#print axioms energy_residual_quad
#print axioms gluingLoss_quad
end AdS5CFT4.Perturbative.QSC.Gluing
