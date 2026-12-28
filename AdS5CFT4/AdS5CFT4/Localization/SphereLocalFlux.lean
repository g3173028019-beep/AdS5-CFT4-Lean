import AdS5CFT4.Localization.SphereLocalPeriod
import AdS5CFT4.Localization.SphereProjectedFlux
/-! # Mixed local/Wilson 2d curvature dictionary with actual smeared sources
Use the real finite area measure dc dφ and project the constant mode
of an arbitrary nonzero-area measurable local patch. The normalized
patch test has integral 1. Its covariance with the actual north-cap
flux equals the complementary area fraction when the patch is inside
and minus the north area fraction outside. For two disjoint local
patches the covariance is exactly −1/(4π). Thus separated limits do
not replace a distributional curvature by a pointwise random value.
Conventions here follow arXiv:0906.1572 Eq.3.13,3.17,3.22,3.25:
the curvature coefficient g²_2d=−g²_YM/(2π) at unit radius, equal
to twice the previous two-circle paper's g²_2d. Local map i*F adds
one i per insertion; the CCW loop holonomy is in anti-Hermitian
conventions. Analytic continuation is physical input, not a
positive full compact gauge measure at negative coupling.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.SphereLocalFlux
open SphereProjectedFlux SphereWilsonPeriod SphereLocalPeriod SphereWilsonGeometry

def patchMass(U:Set Coord):ℝ:=sphereMeasure.real U
def patch(U:Set Coord)(p:Coord):ℝ:=U.indicator (fun _ ↦1/patchMass U) p
def localProjected(U:Set Coord)(p:Coord):ℝ:=patch U p-1/(4*π)

theorem patch_i {U:Set Coord}(M:MeasurableSet U):Integrable (patch U) sphereMeasure:=
  (integrable_const _).indicator M

theorem patch_one {U:Set Coord}(M:MeasurableSet U)(P:0<patchMass U):
    (∫p,patch U p ∂sphereMeasure)=1:=by
  unfold patch
  rw [integral_indicator M,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,←Measure.real]
  change patchMass U*(1/patchMass U)=1
  field_simp [P.ne']

theorem projected_cap_zero {c:ℝ}(C:c∈Icc (-1:ℝ) 1):
    (∫p,project c p ∂sphereMeasure)=0:=by
  unfold project
  rw [integral_sub (cap_i c) (integrable_const _),cap_integral C.1 C.2,
    integral_const,smul_eq_mul,sphere_mass]
  unfold capArea
  field_simp [pi_ne_zero] <;>ring

theorem proj_i(c:ℝ):Integrable (project c) sphereMeasure:=(cap_i c).sub (integrable_const _)

def mixedCov(c:ℝ)(U:Set Coord):ℝ:=∫p,localProjected U p*project c p ∂sphereMeasure

theorem patch_prepare {U:Set Coord}(M:MeasurableSet U){c v:ℝ}
    (V:∀p∈U,cap c p=v)(p:Coord):
    localProjected U p*project c p=(v-capArea c/(4*π))*patch U p-(1/(4*π))*project c p:=by
  unfold localProjected
  by_cases H:p∈U
  · rw [show project c p=v-capArea c/(4*π) by unfold project;rw [V p H]]
    ring
  · simp only [patch,Set.indicator_of_notMem H,zero_sub,zero_mul]
    ring

theorem actual_mixed_cov {U:Set Coord}(M:MeasurableSet U)(P:0<patchMass U)
    {c v:ℝ}(C:c∈Icc (-1:ℝ) 1)(V:∀p∈U,cap c p=v):
    mixedCov c U=v-capArea c/(4*π):=by
  unfold mixedCov
  simp_rw [patch_prepare M V]
  rw [integral_sub ((patch_i M).const_mul _) ((proj_i c).const_mul _),
    integral_const_mul,integral_const_mul,patch_one M P,projected_cap_zero C,mul_one,mul_zero,sub_zero]

theorem cov_inside {U:Set Coord}(M:MeasurableSet U)(P:0<patchMass U)
    {c:ℝ}(C:c∈Icc (-1:ℝ) 1)(V:∀p∈U,c<p.1):
    mixedCov c U=(1+c)/2:=by
  have H:∀p∈U,cap c p=1:=by
    intro p Q
    exact Set.indicator_of_mem (V p Q) _
  rw [actual_mixed_cov M P C H]
  unfold capArea
  field_simp [pi_ne_zero] <;>ring

theorem cov_outside {U:Set Coord}(M:MeasurableSet U)(P:0<patchMass U)
    {c:ℝ}(C:c∈Icc (-1:ℝ) 1)(V:∀p∈U,p.1≤c):
    mixedCov c U= -(1-c)/2:=by
  have H:∀p∈U,cap c p=0:=by
    intro p Q
    exact Set.indicator_of_notMem (not_lt_of_ge (V p Q)) _
  rw [actual_mixed_cov M P C H]
  unfold capArea
  field_simp [pi_ne_zero] <;>ring

def localCov(U V:Set Coord):ℝ:=∫p,localProjected U p*localProjected V p ∂sphereMeasure

theorem distinct_patch_product {U V:Set Coord}(D:Disjoint U V)(p:Coord):
    patch U p*patch V p=0:=by
  by_cases H:p∈U
  · have J:p∉V:=fun Q ↦Set.disjoint_left.mp D H Q
    simp [patch,Set.indicator_of_notMem J]
  · simp [patch,Set.indicator_of_notMem H]

theorem actual_local_cov {U V:Set Coord}(MU:MeasurableSet U)(MV:MeasurableSet V)
    (PU:0<patchMass U)(PV:0<patchMass V)(D:Disjoint U V):
    localCov U V= -(1/(4*π)):=by
  have E(p:Coord):localProjected U p*localProjected V p=
      -(1/(4*π))*patch U p-(1/(4*π))*patch V p+(1/(4*π))^2:=by
    unfold localProjected
    rw [sub_mul,mul_sub,mul_sub,distinct_patch_product D]
    ring
  unfold localCov
  simp_rw [E]
  have I:Integrable (fun p ↦-(1/(4*π))*patch U p) sphereMeasure:=(patch_i MU).const_mul _
  have J:Integrable (fun p ↦(1/(4*π))*patch V p) sphereMeasure:=(patch_i MV).const_mul _
  have IJ:Integrable (fun p ↦-(1/(4*π))*patch U p-(1/(4*π))*patch V p) sphereMeasure:=I.sub J
  rw [integral_add IJ (integrable_const _),integral_sub I J,
    integral_const_mul,integral_const_mul,patch_one MU PU,patch_one MV PV,
    integral_const,smul_eq_mul,sphere_mass]
  field_simp [pi_ne_zero] <;>ring

def gTwo(g:ℝ):ℝ:= -g/(2*π)
def fourMixed(g a b s:ℝ):ℂ:=
  -Complex.I*(g/(4*π^2):ℝ)*(∫t in (0:ℝ)..2*π,mixedKernel a b t s)
def twoMixed(g c:ℝ)(U:Set Coord):ℂ:=Complex.I*(gTwo g:ℂ)*(mixedCov c U:ℂ)
def fourLocal(g a b t s:ℝ):ℂ:=(g/(4*π^2):ℝ)*localKernel a b t s
def twoLocal(g:ℝ)(U V:Set Coord):ℂ:=-(gTwo g:ℂ)*(localCov U V:ℂ)

theorem mixed_inside {a b:ℝ}(A0:a∈Icc (0:ℝ) π)(B0:b∈Icc (0:ℝ) π)(H:cos a<cos b)
    {U:Set Coord}(M:MeasurableSet U)(P:0<patchMass U)(V:∀p∈U,cos a<p.1)(g s:ℝ):
    fourMixed g a b s=twoMixed g (cos a) U:=by
  rw [fourMixed,twoMixed,inside A0 B0 H,cov_inside M P ⟨neg_one_le_cos a,cos_le_one a⟩ V]
  unfold gTwo south
  push_cast
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero] <;>ring

theorem mixed_outside {a b:ℝ}(A0:a∈Icc (0:ℝ) π)(B0:b∈Icc (0:ℝ) π)(H:cos b<cos a)
    {U:Set Coord}(M:MeasurableSet U)(P:0<patchMass U)(V:∀p∈U,p.1≤cos a)(g s:ℝ):
    fourMixed g a b s=twoMixed g (cos a) U:=by
  rw [fourMixed,twoMixed,outside A0 B0 H,cov_outside M P ⟨neg_one_le_cos a,cos_le_one a⟩ V]
  unfold gTwo north
  push_cast
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero] <;>ring

theorem local_dictionary {a b t s:ℝ}(D0:distSq a b t s≠0)
    {U V:Set Coord}(MU:MeasurableSet U)(MV:MeasurableSet V)
    (PU:0<patchMass U)(PV:0<patchMass V)(D:Disjoint U V)(g:ℝ):
    fourLocal g a b t s=twoLocal g U V:=by
  rw [fourLocal,twoLocal,local_constant D0,actual_local_cov MU MV PU PV D]
  unfold gTwo
  push_cast
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero] <;>ring

#print axioms actual_mixed_cov
#print axioms actual_local_cov
#print axioms mixed_inside
#print axioms mixed_outside
#print axioms local_dictionary
end AdS5CFT4.Localization.SphereLocalFlux
