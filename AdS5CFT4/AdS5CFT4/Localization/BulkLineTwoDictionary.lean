import AdS5CFT4.Localization.BulkLineTwoColor
import AdS5CFT4.Localization.BulkLineTwoSew
import AdS5CFT4.Localization.KonishiLineBOE
/-! Actual connected leading mixed diagram of two local quadratic
bulk operators in the fundamental straight Wilson defect.
One direct bulk contraction and two line attachments, summed over
the two orders, at arbitrary finite SU(N) and actual complex
polarizations. The free-field diagram selection/input is distinct
from the full interacting correlator. -/
noncomputable section
open Real Finset MeasureTheory Set
namespace AdS5CFT4.Localization.BulkLineTwo
open KonishiLine DefectWeak
abbrev Y:=Fin 6→ℂ
def dot(y v:Y):ℂ:=∑i,y i*v i
def amp(N:ℕ)(κ:ℝ)(y v:Y):ℂ:=(κ:ℂ)^3*oneOrdering N*dot y v*y 5*v 5
def rawDiagram(N:ℕ)(κ:ℝ)(y v:Y)(r z s w D:ℝ):ℂ:=
  amp N κ y v*orderedTwo r z s w/(D:ℂ)^2

theorem actual_diagram{N:ℕ}(H:1<N)(κ:ℝ)(y v:Y){r s:ℝ}(R:0<r)(S:0<s)(z w D:ℝ):
    rawDiagram N κ y v r z s w D=
      ((κ:ℂ)^3*cas N (1/N)*π^2*dot y v*y 5*v 5)/((r:ℂ)*(s:ℂ)*(D:ℂ)^2):=by
  unfold rawDiagram amp
  rw [original_color (by omega),line_su (by omega),actual_two_sew R S]
  push_cast;ring

/-- The actual single-contraction bulk OPE flavor matrix; retain its
traceful Konishi component and its traceless 20' component. -/
abbrev Q6:=Fin 6→Fin 6→ℂ
def symPair(y v:Y):Q6:=fun i j↦(y i*v j+v i*y j)/2
def tr6(Q:Q6):ℂ:=∑i,Q i i
def sing(Q:Q6):Q6:=fun i j↦if i=j then tr6 Q/6 else 0
def st(Q:Q6):Q6:=fun i j↦Q i j-sing Q i j
theorem trace_pair(y v:Y):tr6 (symPair y v)=dot y v:=by
  unfold tr6 symPair dot
  apply sum_congr rfl;intro i _;ring
theorem trace_st(Q:Q6):tr6 (st Q)=0:=by
  unfold tr6 st sing
  simp only [if_true,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold tr6;ring
theorem source_split(Q:Q6):Q 5 5=sing Q 5 5+st Q 5 5:=by unfold st;ring
theorem pair_source(y v:Y):symPair y v 5 5=y 5*v 5:=by unfold symPair;ring

def rawTensorOne(N:ℕ)(κ:ℝ)(Q:Q6)(r z:ℝ):ℂ:=
  (κ:ℂ)^2*lineTraceColor N*Q 5 5*↑(∫t:ℝ,leg r z t*(∫u in Iio t,leg r z u))
theorem tensor_one{N:ℕ}(H:1<N)(κ:ℝ)(Q:Q6){r:ℝ}(R:0<r)(z:ℝ):
    rawTensorOne N κ Q r z=(κ:ℂ)^2*cas N (1/N)*Q 5 5*(π:ℂ)^2/(2*(r:ℂ)^2):=by
  unfold rawTensorOne
  rw [line_su (by omega),actual_ordered R z];push_cast;ring
theorem sing_link(K:Q6):sing K 5 5=tr6 K/6:=by simp [sing]
theorem tensor_decomp(N:ℕ)(κ:ℝ)(Q:Q6)(r z:ℝ):
    rawTensorOne N κ Q r z=rawTensorOne N κ (sing Q) r z+rawTensorOne N κ (st Q) r z:=by
  unfold rawTensorOne st;ring
theorem konishi_component(N:ℕ)(κ:ℝ)(y v:Y)(r z:ℝ):
    rawTensorOne N κ (sing (symPair y v)) r z=(dot y v/6)*↑(rawOne N κ kon r z):=by
  unfold rawTensorOne rawOne
  rw [sing_link,trace_pair,source_kon]
  push_cast;ring

def rawBulkCoeff(N:ℕ)(κ:ℝ)(y v:Y)(r z:ℝ):ℂ:=
  2*κ*dot y v*(rawTensorOne N κ (sing (symPair y v)) r z+
    rawTensorOne N κ (st (symPair y v)) r z)
theorem bulk_channel_exact{N:ℕ}(H:1<N)(κ:ℝ)(y v:Y){r:ℝ}(R:0<r)(z:ℝ):
    rawBulkCoeff N κ y v r z=
    (κ:ℂ)^3*cas N (1/N)*(π:ℂ)^2*dot y v*y 5*v 5/(r:ℂ)^2:=by
  unfold rawBulkCoeff
  rw [←tensor_decomp,tensor_one H κ _ R,pair_source]
  ring

/-- Coefficient of the actual single fixed scalar insertion in the
two-ordered-branch bulk-line mixed diagram. The 6 independent line
letters use engineering normalization κ C_F before division. -/
def rawLetterCoeff(N:ℕ)(κ:ℝ)(y:Y)(i:Fin 6):ℂ:=
  (κ:ℂ)^2*lineTraceColor N*π*y 5*y i
def rawLetterMixed(N:ℕ)(κ:ℝ)(y:Y)(i:Fin 6)(r z t:ℝ):ℂ:=
  (κ:ℂ)^2*lineTraceColor N*y 5*y i*
    ↑(leg r z t*((∫u in Iio t,leg r z u)+(∫u in Ioi t,leg r z u)))
theorem letter_shape{N:ℕ}(H:1<N)(κ:ℝ)(y:Y)(i:Fin 6){r:ℝ}(R:0<r)(z t:ℝ):
    rawLetterMixed N κ y i r z t=rawLetterCoeff N κ y i/((r:ℂ)*((r:ℂ)^2+((t:ℂ)-z)^2)):=by
  unfold rawLetterMixed rawLetterCoeff
  rw [insertion_glue R z t]
  unfold leg;push_cast
  simp only [div_eq_mul_inv,mul_inv];ring
theorem defect_channel_exact{N:ℕ}(H:1<N){κ:ℝ}(K:0<κ)(y v:Y):
    (∑i:Fin 6,rawLetterCoeff N κ y i*rawLetterCoeff N κ v i/((κ:ℂ)*cas N (1/N)))=
      (κ:ℂ)^3*cas N (1/N)*(π:ℂ)^2*dot y v*y 5*v 5:=by
  unfold rawLetterCoeff dot
  rw [line_su (by omega)]
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl;intro i _
  have C:0<cas N (1/N):=color_pos H
  field_simp [show (κ:ℂ)≠0 by exact_mod_cast K.ne',show (cas N (1/N):ℂ)≠0 by exact_mod_cast C.ne']

#print axioms actual_diagram
#print axioms bulk_channel_exact
#print axioms defect_channel_exact
end AdS5CFT4.Localization.BulkLineTwo
