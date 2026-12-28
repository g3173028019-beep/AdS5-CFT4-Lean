import AdS5CFT4.Localization.CuspLadderBirmanFixed
import AdS5CFT4.Perturbative.CuspLadderWeakMass
/-! The actual original scalar-ladder well κ/[8(cosh x+cos φ)]
supplies the normalized measure. Its finite positive mass is the
previously independently integrated ray primitive. The abstract
compact integral eigenvector therefore solves precisely the physical
whole-line attractive-kernel equation. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace AdS5CFT4.Localization.LadderBirman
open AdS5CFT4.Perturbative.CuspLadder (shape shapeMass shape_cont shape_pos shape_bound shape_L1_mass shapeMass_pos)

lemma physical_cos{φ:ℝ}(P:0<φ)(Q:φ<π):-1<cos φ:=by
  simpa [cos_pi] using cos_lt_cos_of_nonneg_of_le_pi P.le le_rfl Q

def shapeProb(φ:ℝ):Measure ℝ:=volume.withDensity (fun x=>ENNReal.ofReal (shape φ x/shapeMass φ))

lemma shape_prob_mass{φ:ℝ}(P:0<φ)(Q:φ<π):IsProbabilityMeasure (shapeProb φ):=by
  constructor
  unfold shapeProb
  have I:Integrable (fun x=>shape φ x/shapeMass φ):=(shape_L1_mass P Q).1.div_const _
  have N:∀ᵐx:ℝ,0 ≤ shape φ x/shapeMass φ:=ae_of_all _ (fun x=>div_nonneg (shape_pos (physical_cos P Q) x).le (shapeMass_pos P Q).le)
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal I N,integral_div]
  change ENNReal.ofReal (shapeMass φ/shapeMass φ)=1
  rw [div_self (shapeMass_pos P Q).ne',ENNReal.ofReal_one]

lemma shape_prob_read{φ:ℝ}(P:0<φ)(Q:φ<π)(F:ℝ→ℝ):
    (∫x,F x ∂shapeProb φ)=(∫x,shape φ x*F x)/shapeMass φ:=by
  have M:Measurable (fun x=>ENNReal.ofReal (shape φ x/shapeMass φ)):=
    ((shape_cont (physical_cos P Q)).div_const _).measurable.ennreal_ofReal
  unfold shapeProb
  rw [integral_withDensity_eq_integral_toReal_smul M (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)),←integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (ENNReal.ofReal (shape φ x/shapeMass φ)).toReal • F x=shape φ x*F x/shapeMass φ
  rw [ENNReal.toReal_ofReal (div_nonneg (shape_pos (physical_cos P Q) x).le (shapeMass_pos P Q).le),smul_eq_mul]
  ring

def physicalNorm(φ:ℝ)(P:0<φ)(Q:φ<π)(a:ℝ):ℝ:=
  ‖@operator (shapeProb φ) (shape_prob_mass P Q) a‖

def drive(κ φ:ℝ)(F:ℝ→ℝ)(x:ℝ):ℝ:=κ*shape φ x*F x

theorem physical_fredholm_solution{κ φ:ℝ}(K:0<κ)(P:0<φ)(Q:φ<π):
    ∃a M:ℝ,0<a ∧ a≤κ*shapeMass φ/2 ∧ physicalNorm φ P Q a=2*a/(κ*shapeMass φ) ∧ 0<M ∧ ∃F:ℝ→ℝ,Continuous F ∧
      (∀x,0<F x ∧ F x≤M) ∧
      (∀x,F x=(∫y,kernel a x y*drive κ φ F y)/(2*a)):=by
  letI:=shape_prob_mass P Q
  have C:0<κ*shapeMass φ:=mul_pos K (shapeMass_pos P Q)
  rcases positive_integral_solution (shapeProb φ) _ C with ⟨a,M,A,B,N,D,F,H,J,E⟩
  refine ⟨a,M,A,B,N,D,F,H,J,?_⟩
  intro x
  rw [E,shape_prob_read P Q]
  have W:(∫y,kernel a x y*drive κ φ F y)=κ*∫y,shape φ y*(kernel a x y*F y):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y;unfold drive;ring
  rw [W]
  field_simp [(shapeMass_pos P Q).ne',A.ne'] <;>ring

lemma drive_cont{κ φ:ℝ}(P:-1<cos φ){F:ℝ→ℝ}(F0:Continuous F):Continuous (drive κ φ F):=
  ((shape_cont P).const_mul _).mul F0

lemma drive_pos{κ φ:ℝ}(K:0<κ)(P:-1<cos φ){F:ℝ→ℝ}(H:∀x,0<F x)(x:ℝ):
    0<drive κ φ F x:=mul_pos (mul_pos K (shape_pos P x)) (H x)

lemma drive_integrable{κ φ:ℝ}(K:0<κ)(P:0<φ)(Q:φ<π){F:ℝ→ℝ}
    (F0:Continuous F){M:ℝ}(H:∀x,0<F x ∧ F x≤M):Integrable (drive κ φ F):=by
  have I:=((shape_L1_mass P Q).1.const_mul (κ*M))
  apply I.mono' ((drive_cont (physical_cos P Q) F0).aestronglyMeasurable)
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (drive_pos K (physical_cos P Q) (fun x=>(H x).1) x).le]
  unfold drive
  have B:=mul_le_mul_of_nonneg_left (H x).2 (mul_nonneg K.le (shape_pos (physical_cos P Q) x).le)
  exact B.trans_eq (by ring)

#print axioms physical_fredholm_solution
#print axioms drive_integrable
end AdS5CFT4.Localization.LadderBirman
