import AdS5CFT4.Moduli.DInstantonEuclideanRicci
import AdS5CFT4.Moduli.DInstantonEuclideanFive
import AdS5CFT4.Moduli.D3RRBianchi
/-! Compare the actual Euclidean ten-metric Ricci tensor with the
continued complex five-form source in every product-adapted orthonormal
frame. The longitudinal four-plane plus actual radial line projects onto
H⁵, and the five transverse tangent directions onto S⁵. The local five-
volume exterior derivatives are the previously verified real top-form
identities, applied separately to the real and imaginary Euclidean parts. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton.EuclideanBackground
open Real Finset Matrix
open scoped BigOperators
open AdS5CFT4.Localization.DInstantonCoordinates
open EuclideanMetric EuclideanFive RR

def radialProj(x:X)(i j:I):ℝ:=ds x i*ds x j/(4*s x)
def extProj(x:X)(i j:I):ℝ:=(1-w i)*cd i j+radialProj x i j
def intProj(x:X)(i j:I):ℝ:=w i*cd i j-radialProj x i j
def extMetric(L:ℝ)(x:X)(i j:I):ℝ:=L^2/s x*extProj x i j
def intMetric(L:ℝ)(x:X)(i j:I):ℝ:=L^2/s x*intProj x i j

theorem projection_metric_split(L:ℝ)(x:X)(i j:I):
    physicalMetric L x i j=extMetric L x i j+intMetric L x i j:=by
  unfold physicalMetric extMetric intMetric extProj intProj
  rw [Matrix.diagonal_apply]
  unfold cd
  split_ifs <;>ring

theorem radial_is_rank_one {x:X}(S:0<s x)(i j:I):
    (∑k,radialProj x i k*radialProj x k j)=radialProj x i j:=by
  unfold radialProj
  have e(k:I):ds x i*ds x k/(4*s x)*(ds x k*ds x j/(4*s x))=
      ds x i*ds x j/(16*s x^2)*(ds x k)^2:=by ring
  simp_rw [e]
  rw [←Finset.mul_sum,transverse]
  field_simp [S.ne']
  ring

theorem independent_radial_rank {x:X}(S:0<s x):
    (∑i,radialProj x i i)=1∧(∑i,extProj x i i)=5∧(∑i,intProj x i i)=5:=by
  have r:(∑i,radialProj x i i)=1:=by
    unfold radialProj
    simp_rw [←sq,←Finset.sum_div,transverse]
    field_simp [S.ne']
  refine ⟨r,?_,?_⟩
  · unfold extProj
    simp only [cd,if_pos rfl,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,r,weight,Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul]
    norm_num [w,Fintype.sum_sum_type]
  · unfold intProj
    simp only [cd,if_pos rfl,mul_one,Finset.sum_sub_distrib,r,weight]
    norm_num [w,Fintype.sum_sum_type]

theorem euclidean_Ricci_split {L:ℝ}{x:X}(lp:0<L)(S:0<s x)(i j:I):
    actualRicci L x i j=(-4/L^2)*extMetric L x i j+(4/L^2)*intMetric L x i j:=by
  rw [physical_Ricci lp S]
  unfold extMetric intMetric extProj intProj radialProj
  field_simp [lp.ne',S.ne']
  ring

def applyTensor(M:I→I→ℝ)(u v:X):ℝ:=∑i,∑j,u i*v j*M i j

theorem tensor_split {L:ℝ}{x:X}(lp:0<L)(S:0<s x)(u v:X):
    applyTensor (actualRicci L x) u v=(-4/L^2)*applyTensor (extMetric L x) u v+(4/L^2)*applyTensor (intMetric L x) u v:=by
  unfold applyTensor
  simp_rw [euclidean_Ricci_split lp S,mul_add,Finset.sum_add_distrib]
  congr 1
  all_goals rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring

/-- Any orthonormal frame adapted to the actual radial/tangent product
metric uses the checked Euclidean complex-bilinear F5 source, with
canonical magnetic coefficient 4/L. No Hermitian conjugation is taken. -/
theorem euclidean_five_Einstein {L:ℝ}{x:X}(lp:0<L)(S:0<s x)(E:RR.IX→X)
    (he:∀i j,applyTensor (extMetric L x) (E i) (E j)=if i=j∧i∈RR.aSet then 1 else 0)
    (hs:∀i j,applyTensor (intMetric L x) (E i) (E j)=if i=j∧i∉RR.aSet then 1 else 0)
    (i j:RR.IX):
    (applyTensor (actualRicci L x) (E i) (E j):ℂ)=euEinsteinSource (4/L) i j:=by
  rw [tensor_split lp S,he,hs,eu_source_exact]
  by_cases e:i=j
  · subst j
    by_cases ai:i∈RR.aSet <;>simp [RR.orientWeight,ai] <;>push_cast <;>field_simp [lp.ne'] <;>ring
  · simp [e]

/-- The original clockwise orientation choice: real part magnetic S⁵
volume, imaginary part electric H⁵ volume. Each is a genuine pulled-back
top form with its own real curved metric volume density. -/
theorem euclidean_five_parts_closed(L f:ℝ)(x:RR.PChart)(hz:0<x.1 4):
    extDeriv (f•RR.sector RR.angularProj (RR.stereographicDensity L)) x=0∧
    extDeriv (f•RR.sector RR.bulkProj (RR.adsDensity L)) x=0:=by
  constructor
  · rw [extDeriv_smul,RR.sector_closed];simp
    unfold RR.stereographicDensity;fun_prop (disch:=positivity)
  · rw [extDeriv_smul,RR.sector_closed];simp
    unfold RR.adsDensity;fun_prop (disch:=exact hz.ne')
#print axioms euclidean_Ricci_split
#print axioms euclidean_five_Einstein
#print axioms euclidean_five_parts_closed
end AdS5CFT4.Moduli.IIB.DualInstanton.EuclideanBackground
