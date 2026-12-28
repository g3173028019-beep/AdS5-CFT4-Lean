import AdS5CFT4.Perturbative.QSCNLOLaurentMeasure
import AdS5CFT4.Perturbative.QSCShortCutSourceBoundary

/-! Physical even/odd Laurent gluing inverses H and K on the
actual inverse-Zhukovsky circle. Their exterior continuations
are the already verified holomorphic Cauchy inverse of the
measured negative coefficients; both boundary banks are genuine. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real
open AdS5CFT4.Perturbative.QSC.Curvature (mode mode_add mode_pow circle mode_L1)
open AdS5CFT4.Perturbative.QSC.ShortCut (sourceSeries sourceContour slit actual_source_inverse actual_source_holomorphic)
set_option backward.isDefEq.respectTransparency false

def posIndex(n:ℕ):ℤ:=(n:ℤ)+1
def negIndex(n:ℕ):ℤ:= -(posIndex n)

theorem pos_index_injective:Function.Injective posIndex:=by intro a b E;unfold posIndex at E;omega
theorem neg_index_injective:Function.Injective negIndex:=by intro a b E;unfold negIndex at E;exact pos_index_injective (neg_injective E)

def posPart(c:ℤ→ℂ)(θ:ℝ):ℂ:=∑' n:ℕ,c (posIndex n)*mode (posIndex n) θ
def negPart(c:ℤ→ℂ)(θ:ℝ):ℂ:=∑' n:ℕ,c (negIndex n)*mode (negIndex n) θ

theorem actual_measured_split(c:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(θ:ℝ):
    measured c θ=c 0+posPart c θ+negPart c θ:=by
  let f:=fun k:ℤ=>c k*mode k θ
  have S:Summable f:=(measured_abs c C θ).of_norm
  have A:Summable (fun n:ℕ=>f (n:ℤ)):=S.comp_injective (by intro a b E;omega)
  have B:Summable (fun n:ℕ=>f (-(n+1):ℤ)):=S.comp_injective neg_index_injective
  unfold measured posPart negPart
  change (∑' k,f k)=c 0+(∑' n:ℕ,f (posIndex n))+(∑' n:ℕ,f (negIndex n))
  rw [←tsum_nat_add_neg_add_one S,Summable.tsum_add A B,A.tsum_eq_zero_add]
  simp [f,posIndex,negIndex,mode]

theorem negPart_reflection(c:ℤ→ℂ)(C:Summable fun k=>‖c k‖)(s:ℂ)
    (H:∀θ:ℝ,measured c (-θ)=s*measured c θ)(θ:ℝ):
    negPart c (-θ)=s*posPart c θ:=by
  unfold negPart posPart
  rw [←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [negIndex,actual_reciprocal_coeff c C s H (posIndex n),mode_neg_arg,neg_neg]
  ring

def Hproj(c:ℤ→ℂ)(θ:ℝ):ℂ:=c 0/2+negPart c θ
def Kproj(c:ℤ→ℂ)(θ:ℝ):ℂ:= -negPart c θ

theorem H_reciprocal(c:ℤ→ℂ)(C:Summable fun k=>‖c k‖)
    (H:∀θ:ℝ,measured c (-θ)=measured c θ)(θ:ℝ):
    Hproj c (-θ)+Hproj c θ=measured c θ:=by
  have A:=negPart_reflection c C 1 (by intro θ;simpa using H θ) θ
  unfold Hproj
  rw [A,one_mul,actual_measured_split c C θ]
  ring

theorem K_reciprocal(c:ℤ→ℂ)(C:Summable fun k=>‖c k‖)
    (K:∀θ:ℝ,measured c (-θ)= -measured c θ)(θ:ℝ):
    Kproj c (-θ)-Kproj c θ=measured c θ:=by
  have P:∀θ:ℝ,measured c (-θ)=(-1:ℂ)*measured c θ:=by intro θ;simpa using K θ
  have A:=negPart_reflection c C (-1) P θ
  have Z:=actual_reciprocal_coeff c C (-1) P 0
  have Z0:c 0=0:=by simp at Z;linear_combination Z/2
  unfold Kproj
  rw [A,actual_measured_split c C θ,Z0]
  ring

def negCoeff(c:ℤ→ℂ)(n:ℕ):ℂ:=c (negIndex n)

theorem negCoeff_abs(c:ℤ→ℂ)(C:Summable fun k=>‖c k‖):Summable (fun n=>‖negCoeff c n‖):=
  C.comp_injective neg_index_injective

theorem actual_neg_boundary(c:ℤ→ℂ)(θ:ℝ):
    negPart c θ=(circle θ)⁻¹*sourceSeries (negCoeff c) (circle θ)⁻¹:=by
  unfold negPart sourceSeries
  rw [←tsum_mul_left]
  apply tsum_congr
  intro n
  have Z:circle θ≠0:=by unfold circle AdS5CFT4.Perturbative.QSC.Curvature.mode;exact Complex.exp_ne_zero _
  rw [negCoeff,negIndex,←mode_pow,zpow_neg,posIndex,zpow_add₀ Z,zpow_natCast,zpow_one,mul_inv_rev]
  rw [←inv_pow]
  ring

def Hbulk(g:ℝ)(c:ℤ→ℂ)(u:ℂ):ℂ:=c 0/2+sourceContour g u (negCoeff c)
def Kbulk(g:ℝ)(c:ℤ→ℂ)(u:ℂ):ℂ:= -sourceContour g u (negCoeff c)

theorem Hbulk_holomorphic(g:ℝ)(G:0<g)(c:ℤ→ℂ)(C:Summable fun k=>‖c k‖):
    DifferentiableOn ℂ (Hbulk g c) (slit g):=
  (differentiableOn_const _).add (actual_source_holomorphic g G _ (negCoeff_abs c C))

theorem Kbulk_holomorphic(g:ℝ)(G:0<g)(c:ℤ→ℂ)(C:Summable fun k=>‖c k‖):
    DifferentiableOn ℂ (Kbulk g c) (slit g):=
  (actual_source_holomorphic g G _ (negCoeff_abs c C)).neg

#print axioms H_reciprocal
#print axioms K_reciprocal
#print axioms actual_neg_boundary
#print axioms Hbulk_holomorphic
end AdS5CFT4.Perturbative.QSC.NLOLaurent
