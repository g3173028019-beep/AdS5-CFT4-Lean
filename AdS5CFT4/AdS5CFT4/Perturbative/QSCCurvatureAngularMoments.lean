import AdS5CFT4.Perturbative.QSCCurvatureFourierBessel
import AdS5CFT4.Perturbative.QSCCurvatureLaurent
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Measured full-circle Fourier projection of the exact six
regularized curvature terms. Both the arbitrary-g constant
kernel cancellation and the weak-limit second moment are
actual Bochner torus integrals, reduced by genuine Fourier
orthogonality and summable Bessel tails. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature
open Complex Real MeasureTheory Set Filter
open scoped Topology

abbrev anglePair:=circleMeasure.prod circleMeasure

def avg2(f:ℝ×ℝ→ℂ):ℂ:=(1/(2*(π:ℂ)))^2*∫ p,f p ∂anglePair

def moment(f:ℝ→ℂ)(r:ℕ)(k:ℤ):ℂ:=avg (fun θ=>f θ^r*mode k θ)

def Term.angle(m:Term)(f:ℝ→ℂ)(p:ℝ×ℝ):ℂ:=
  m.c*((f p.1^m.ak*mode m.k p.1)*(f p.2^m.bk*mode m.l p.2))
def angleSum(ms:List Term)(f:ℝ→ℂ)(p:ℝ×ℝ):ℂ:=(ms.map (fun m=>m.angle f p)).sum

theorem continuous_circle_L1{f:ℝ→ℂ}(C:Continuous f):Integrable f circleMeasure:=
  (C.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem moment_L1{f:ℝ→ℂ}(C:Continuous f)(r:ℕ)(k:ℤ):
    Integrable (fun θ=>f θ^r*mode k θ) circleMeasure:=
  continuous_circle_L1 ((C.pow r).mul (show Continuous (mode k) by unfold mode;fun_prop))

theorem term_L1(m:Term){f:ℝ→ℂ}(C:Continuous f):Integrable (m.angle f) anglePair:=by
  unfold Term.angle
  exact ((moment_L1 C m.ak m.k).mul_prod (moment_L1 C m.bk m.l)).const_mul m.c

theorem sum_L1(ms:List Term){f:ℝ→ℂ}(C:Continuous f):Integrable (angleSum ms f) anglePair:=by
  induction ms with
  | nil=>
    change Integrable (fun _=>0) anglePair
    exact integrable_zero _ _ _
  | cons m ms IH=>
    have E:angleSum (m::ms) f=m.angle f+angleSum ms f:=by
      funext p
      simp [angleSum]
    rw [E]
    exact (term_L1 m C).add IH

theorem angle_equiv(ms:List Term)(f:ℝ→ℂ)(p:ℝ×ℝ):
    total ms (circle p.1) (circle p.2) (f p.1) (f p.2)=angleSum ms f p:=by
  unfold total angleSum
  congr 1
  apply List.map_congr_left
  intro z _
  unfold Term.eval Term.angle
  rw [mode_pow,mode_pow]
  ring

theorem avg_term(m:Term)(f:ℝ→ℂ):
    avg2 (m.angle f)=m.c*moment f m.ak m.k*moment f m.bk m.l:=by
  unfold avg2 Term.angle moment avg
  rw [integral_const_mul,integral_prod_mul (fun θ:ℝ=>f θ^m.ak*mode m.k θ) (fun θ:ℝ=>f θ^m.bk*mode m.l θ)]
  ring

theorem avg_sum(ms:List Term){f:ℝ→ℂ}(C:Continuous f):
    avg2 (angleSum ms f)=
      (ms.map (fun m=>m.c*moment f m.ak m.k*moment f m.bk m.l)).sum:=by
  induction ms with
  | nil=>simp [angleSum,avg2]
  | cons m ms IH=>
    have E:(angleSum (m::ms) f)=(fun p=>m.angle f p+angleSum ms f p):=by funext p;simp [angleSum]
    rw [E]
    unfold avg2
    rw [integral_add (term_L1 m C) (sum_L1 ms C),mul_add]
    change avg2 (m.angle f)+avg2 (angleSum ms f)=_
    rw [avg_term,IH]
    rfl

theorem moment0(f:ℝ→ℂ)(k:ℤ):moment f 0 k=(if k=0 then 1 else 0):=by
  simpa [moment] using actual_mode_average k

theorem moment_h_one(c:ℝ):moment (h c) 1 1=tRatio c:=by
  simpa [moment,tRatio] using hMode_pos c 0
theorem moment_h_three(c:ℝ):moment (h c) 1 3=sRatio c:=by
  simpa [moment,sRatio] using hMode_pos c 1
theorem moment_h_neg1(c:ℝ):moment (h c) 1 (-1)=0:=by
  simpa [moment] using hMode_nonpos c (-1) (by norm_num)
theorem moment_h_neg3(c:ℝ):moment (h c) 1 (-3)=0:=by
  simpa [moment] using hMode_nonpos c (-3) (by norm_num)

def angularWeight(c:ℝ)(p:ℝ×ℝ):ℂ:=
  regular (tRatio c) (sRatio c) (h c p.1) (h c p.2) (circle p.1) (circle p.2)

theorem actual_zero_mode(c:ℝ):avg2 (angularWeight c)=0:=by
  have E:angularWeight c=angleSum (allTerms (tRatio c) (sRatio c)) (h c):=by
    funext p
    unfold angularWeight
    have N(θ:ℝ):circle θ≠0:=Complex.exp_ne_zero _
    rw [actual_all_terms _ _ _ _ (circle p.1) (circle p.2) (N _) (N _),angle_equiv]
  rw [E,avg_sum _ (h_fixed_continuous c)]
  simp [allTerms,part1,part2,part3,part4,part5,part6,moment0,moment_h_one,moment_h_three,moment_h_neg1,moment_h_neg3]
  ring

def chord(p:ℝ×ℝ):ℝ:=2*(Real.cos p.1-Real.cos p.2)

theorem circle_real_sum(θ:ℝ):circle θ+(circle θ)⁻¹=(2*Real.cos θ:ℝ):=by
  rw [←show circle θ^(-1:ℤ)=(circle θ)⁻¹ by simp,mode_pow]
  unfold circle mode
  push_cast
  rw [show (1:ℂ)*(θ:ℂ)*Complex.I=θ*Complex.I by ring,
    show (-1:ℂ)*(θ:ℂ)*Complex.I=(-θ:ℝ)*Complex.I by push_cast;ring,
    Complex.exp_mul_I,Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg,Complex.sin_neg]
  ring

theorem weight_zero(p:ℝ×ℝ):
    angularWeight 0 p=regular 1 0 (circle p.1)⁻¹ (circle p.2)⁻¹ (circle p.1) (circle p.2):=by
  unfold angularWeight
  rw [t_zero,s_zero,h_zero,h_zero,←mode_pow (-1) p.1,←mode_pow (-1) p.2]
  simp

theorem actual_weak_moment:
    avg2 (fun p=>angularWeight 0 p*(chord p:ℂ)^2)=-16:=by
  have E:(fun p=>angularWeight 0 p*(chord p:ℂ)^2)=angleSum weakMomentTerms (fun _=>0):=by
    funext p
    rw [weight_zero]
    have H:(chord p:ℂ)=circle p.1+(circle p.1)⁻¹-circle p.2-(circle p.2)⁻¹:=by
      rw [show circle p.1+(circle p.1)⁻¹-circle p.2-(circle p.2)⁻¹=
        (circle p.1+(circle p.1)⁻¹)-(circle p.2+(circle p.2)⁻¹) by ring,
        circle_real_sum,circle_real_sum]
      unfold chord;push_cast;ring
    have N(θ:ℝ):circle θ≠0:=Complex.exp_ne_zero _
    rw [H,actual_weak_moment_terms (circle p.1) (circle p.2) (N _) (N _),angle_equiv weakMomentTerms (fun _=>0) p]
  rw [E,avg_sum _ continuous_const]
  norm_num [weakMomentTerms,moment0]

#print axioms actual_zero_mode
#print axioms actual_weak_moment
end AdS5CFT4.Perturbative.QSC.Curvature
