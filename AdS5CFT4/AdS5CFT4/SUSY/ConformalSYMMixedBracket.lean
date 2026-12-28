import AdS5CFT4.SUSY.ClassicalSYMReduction
/-! Original flat-space conformal supercharges of classical
4d N=4 SYM, in the same commuting-spinor/odd-generator convention
as ClassicalSYMVariation. Source physical input is the conformal
gaugino term (Pestun 0712.2824, Γ_{μI}Φ^I D^με/2 =
−2Φ^IΓ_I η in flat space with ∂_με=Γ_μη).
Here we evaluate one P and one S (opposite-chirality seed).
The local bosonic bracket is not a supersymmetry action-invariance
or full interacting quantum representation theorem. -/
set_option maxRecDepth 4000
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin AdS5CFT4.Gauge

abbrev extIndex (μ:Space):I10:=labelEquiv.symm (.inl μ)
abbrev intIndex (a:ScalarLabel):I10:=labelEquiv.symm (.inr a)
def confSlash(x:Space→ℂ):M32:=∑μ:Space,x μ • lowerGamma (extIndex μ)
def confParameter(x:Space→ℂ)(η:V32):V32:=confSlash x *ᵥ η
def scaleCoeff(s η:V32):ℂ:= -2*bil s η chargeC
def mixedTensor(s η:V32)(i j:I10):ℂ:=
 -2*bil s η (chargeC*lowerGamma i*lowerGamma j)
def mixedVcoeff(s η:V32)(i:I10)(μ:Space):ℂ:=
 -2*bil s η (chargeC*g10 i*lowerGamma (extIndex μ))
def scalarCorrectionCoeff(s η:V32)(i:I10)(a:ScalarLabel):ℂ:=
 -2*bil s η (chargeC*lowerGamma i*g10 (intIndex a))

variable {X:Type*}[AddCommGroup X][Module ℂ X]
def confExtra(η:V32)(Y:ScalarLabel→X)(k:S32):X:=
 ∑a:ScalarLabel,(-2*((g10 (intIndex a)) *ᵥ η) k) • Y a
def confGaugino(x:Space→ℂ)(η:V32)(F:I10→I10→X)(Y:ScalarLabel→X)(k:S32):X:=
 deltaGaugino (confParameter x η) F k+confExtra η Y k
def mixedBracket(s η:V32)(x:Space→ℂ)(F:I10→I10→X)(Y:ScalarLabel→X)(i:I10):X:=
 deltaGauge s (confGaugino x η F Y) i+
 deltaGauge (confParameter x η) (deltaGaugino s F) i

lemma actual_extra(s η:V32)(Y:ScalarLabel→X)(i:I10):
 deltaGauge s (confExtra η Y) i=
 ∑a:ScalarLabel,scalarCorrectionCoeff s η i a • Y a:=by
 unfold deltaGauge confExtra scalarCorrectionCoeff
 simp only [Finset.smul_sum,smul_smul]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro a _
 rw [←Finset.sum_smul]
 apply congrArg (fun c:ℂ=>c • Y a)
 have E:(∑k:S32,(s ᵥ* (chargeC*lowerGamma i)) k*
   (-2*((g10 (intIndex a)) *ᵥ η) k))=
   -2*((s ᵥ* (chargeC*lowerGamma i)) ⬝ᵥ ((g10 (intIndex a)) *ᵥ η)):=by
  unfold dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring
 rw [E,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
 change -2*bil s η ((chargeC*lowerGamma i)*g10 (intIndex a))=_
 rfl

theorem actual_mixed_bracket(s η:V32)(x:Space→ℂ)(F:I10→I10→X)(Y:ScalarLabel→X)
 (sk:∀j k,F j k= -F k j)(diag:∀j,F j j=0)(i:I10):
 mixedBracket s η x F Y i=
 (∑j:I10,velocity s (confParameter x η) j • F j i)+
 ∑a:ScalarLabel,scalarCorrectionCoeff s η i a • Y a:=by
 unfold mixedBracket confGaugino
 have E:deltaGauge s (fun k=>deltaGaugino (confParameter x η) F k+confExtra η Y k) i=
   deltaGauge s (deltaGaugino (confParameter x η) F) i+deltaGauge s (confExtra η Y) i:=by
  simp [deltaGauge,smul_add,Finset.sum_add_distrib]
 rw [E,add_assoc,add_comm (deltaGauge s (confExtra η Y) i),←add_assoc]
 change oddBracket s (confParameter x η) F i+deltaGauge s (confExtra η Y) i=_
 rw [gauge_field_closes _ _ F sk diag,actual_extra]
#print axioms actual_extra
#print axioms actual_mixed_bracket
end AdS5CFT4.SUSY.ClassicalSYM
