import AdS5CFT4.SUSY.ZaremboCount
import Mathlib.Analysis.Calculus.Deriv.Basic
/-! Actual tangent-dependent scalar coupling of Zarembo's Wilson line.
The classical local variation criterion is physical input
hep-th/0205160v4 Eq.2.4–2.8. In the fixed orthonormal injection of the
four Euclidean tangent directions into the six scalar labels, the
common constant Poincare spinors depend exactly on the span of
velocity vectors. No claim about special conformal enhancements,
supersymmetry of a quantum regularization, or a global string surface. -/
noncomputable section
open AdS4CFT3.HopfClifford BigOperators
namespace AdS5CFT4.SUSY.Zarembo
abbrev Tangent:=Slot→ℝ
abbrev Scalar:=Slot⊕Bool
def scalar(t:Tangent):Scalar→ℝ:=Sum.elim t (fun _=>0)
def scalarGamma(i:Scalar):EndV:=i.elim Y last
def normSq(t:Tangent):ℝ:=∑j,(t j)^2
def speed(t:Tangent):ℝ:=Real.sqrt (normSq t)
def theta(t:Tangent)(i:Scalar):ℝ:=scalar t i/speed t
theorem scalar_isometry(t:Tangent):∑i:Scalar,(scalar t i)^2=normSq t:=by
 rw [Fintype.sum_sum_type]
 simp [scalar,normSq]
lemma norm_nonneg(t:Tangent):0≤normSq t:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
lemma speed_sq(t:Tangent):speed t^2=normSq t:=Real.sq_sqrt (norm_nonneg t)
theorem unit_theta(t:Tangent)(hs:0<speed t):∑i:Scalar,(theta t i)^2=1:=by
 simp only [theta,div_eq_mul_inv,mul_pow,←Finset.sum_mul,inv_pow]
 rw [scalar_isometry,←speed_sq,mul_inv_cancel₀ (pow_ne_zero _ hs.ne')]
theorem physical_scalar(t:Tangent)(hs:0<speed t)(i:Scalar):speed t*theta t i=scalar t i:=by
 unfold theta;field_simp [hs.ne']

def variation(v:V):Tangent→ₗ[ℝ]V where
 toFun t:=∑j,t j • gate j v
 map_add' a b:=by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
 map_smul' c t:=by simp [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

def physicalVariation(v:V)(t:Tangent):V:=
 (∑j:Slot,t j • (Complex.I • X j v)) +
 (∑i:Scalar,scalar t i • scalarGamma i v)
/-- Actual normalized tangent times scalar polarizations give precisely
the same algebraic variation. -/
theorem actual_variation(v:V)(t:Tangent):physicalVariation v t=variation v t:=by
 rw [physicalVariation,Fintype.sum_sum_type]
 simp [scalar,scalarGamma,variation,gate,smul_add,Finset.sum_add_distrib]
theorem normalized_variation(v:V)(t:Tangent)(hs:0<speed t):
 (∑j:Slot,t j • (Complex.I • X j v)) +
 (∑i:Scalar,(speed t*theta t i) • scalarGamma i v)=variation v t:=by
 simp_rw [physical_scalar t hs]
 exact actual_variation v t

def velocity(x:ℝ→Tangent)(t:ℝ):Tangent:=fun j=>deriv (fun u=>x u j) t
def ax(j:Slot):Tangent:=Pi.single j 1
def axisSpan(J:State):Submodule ℝ Tangent:=Submodule.span ℝ (ax '' (J:Set Slot))
lemma variation_axis(v:V)(j:Slot):variation v (ax j)=gate j v:=by
 simp [variation,ax,Pi.single_apply,ite_smul]
theorem tangent_span_iff(x:ℝ→Tangent)(S:Set ℝ)(J:State)(v:V)
 (hspan:Submodule.span ℝ (velocity x '' S)=axisSpan J):
 (∀t∈S,physicalVariation v (velocity x t)=0)↔∀j∈J,gate j v=0:=by
 simp_rw [actual_variation]
 constructor
 · intro H j hj
   have T:Submodule.span ℝ (velocity x '' S)≤LinearMap.ker (variation v):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact H t ht
   rw [hspan] at T
   have E:ax j∈axisSpan J:=Submodule.subset_span ⟨j,hj,rfl⟩
   have K:=T E
   change variation v (ax j)=0 at K
   simpa only [variation_axis] using K
 · intro H t ht
   have T:axisSpan J≤LinearMap.ker (variation v):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change variation v (ax j)=0
    rw [variation_axis]
    exact H j hj
   rw [←hspan] at T
   exact T (Submodule.subset_span ⟨t,ht,rfl⟩)
def contourSeeds(x:ℝ→Tangent)(S:Set ℝ):Submodule ℂ V where
 carrier:={v | chir v=v ∧ ∀t∈S,physicalVariation v (velocity x t)=0}
 zero_mem':=by simp [physicalVariation]
 add_mem':=by
  intro u v hu hv
  change chir u=u ∧ ∀t∈S,physicalVariation u (velocity x t)=0 at hu
  change chir v=v ∧ ∀t∈S,physicalVariation v (velocity x t)=0 at hv
  change chir (u+v)=u+v ∧ ∀t∈S,physicalVariation (u+v) (velocity x t)=0
  refine ⟨by simp [hu.1,hv.1],?_⟩
  intro t ht
  have E:physicalVariation (u+v) (velocity x t)=physicalVariation u (velocity x t)+physicalVariation v (velocity x t):=by
   simp only [physicalVariation,map_add,smul_add,Finset.sum_add_distrib];abel
  rw [E,hu.2 t ht,hv.2 t ht,add_zero]
 smul_mem':=by
  intro c v hv
  change chir v=v ∧ ∀t∈S,physicalVariation v (velocity x t)=0 at hv
  change chir (c • v)=c • v ∧ ∀t∈S,physicalVariation (c • v) (velocity x t)=0
  refine ⟨by simp [hv.1],?_⟩
  intro t ht
  have E:physicalVariation (c • v) (velocity x t)=c • physicalVariation v (velocity x t):=by
   simp only [physicalVariation,map_smul]
   rw [smul_add,Finset.smul_sum,Finset.smul_sum]
   congr 1
   · apply Finset.sum_congr rfl
     intro j hj
     rw [smul_comm Complex.I c,smul_comm (velocity x t j) c]
   · apply Finset.sum_congr rfl
     intro i hi
     rw [smul_comm (scalar (velocity x t) i) c]
  rw [E,hv.2 t ht,smul_zero]
theorem actual_contour_seeds(x:ℝ→Tangent)(S:Set ℝ)(J:State)
 (hspan:Submodule.span ℝ (velocity x '' S)=axisSpan J):
 contourSeeds x S=selected J:=by
 ext v
 change (chir v=v ∧ ∀t∈S,physicalVariation v (velocity x t)=0)↔(chir v=v ∧ ∀j∈J,gate j v=0)
 rw [tangent_span_iff x S J v hspan]
theorem arbitrary_contour(x:ℝ→Tangent)(S:Set ℝ)(J:State)
 (hspan:Submodule.span ℝ (velocity x '' S)=axisSpan J):
 Module.finrank ℂ (contourSeeds x S)=2^(4-J.card):=by
 rw [actual_contour_seeds x S J hspan,actual_dimension]
#print axioms unit_theta
#print axioms normalized_variation
#print axioms tangent_span_iff
#print axioms arbitrary_contour
end AdS5CFT4.SUSY.Zarembo
