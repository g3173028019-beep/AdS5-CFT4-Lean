import AdS5CFT4.Localization.BPSTConnection
import AdS5CFT4.Protected.ScalarBoundaryFlux
/-! # Unit instanton number and the actual normalized Δ=4 bulk/BPST kernel
The 32π² is from the SU(2) color trace. The independent bulk prefactor
comes from the mass of the scalar kernel in four boundary dimensions.
Their agreement is pointwise, not merely equality of size dependence. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.BPSTDictionary
open BPSTConnection AdS5CFT4.Protected.Witten
def q (a x : E4) : X := fun i ↦(x-a) i
def density (r : ℝ) (a x : E4) := sumF2 r (q a x)/(32*π^2)
theorem distance (a x : E4) : n2 (q a x)=(dist a x)^2 := by
  rw [dist_comm,dist_eq_norm,EuclideanSpace.real_norm_sq_eq];rfl
theorem profile {r : ℝ} (h : 0<r) (a x : E4) :
    density r a x=(6/π^2)*r^4/((dist a x)^2+r^2)^4 := by
  rw [density,actual_density h];unfold D;rw [distance];ring
theorem kernel {r : ℝ} (h : 0<r) (a x : E4) :
    density r a x=K 4 r (dist a x^2) ∧ density r a x=boundaryPeak 4 r a x := by
  have D0 : 0<(dist a x)^2+r^2 := by positivity
  have M := source_prefactor (d:=4) (by norm_num);norm_num at M
  rw [profile h,K,genK,boundaryPeak,scalarBulkKernel]
  generalize E : dist a x^2+r^2=t at D0 ⊢
  norm_num [Real.rpow_neg D0.le,Real.rpow_ofNat,div_pow,div_eq_mul_inv,inv_pow,M] <;>field_simp [D0.ne',pi_ne_zero] <;>ring
theorem unit_charge {r : ℝ} (h : 0<r) (a : E4) : (∫ x : E4,density r a x)=1 := by
  simp_rw [(kernel h _ _).2];exact boundaryPeak_integral (by norm_num) h a
theorem yang_mills {r g : ℝ} (hr : 0<r) (hg : 0<g) (a : E4) :
    (1/(4*g^2))*(∫ x : E4,sumF2 r (q a x))=8*π^2/g^2 := by
  have E (x : E4) : sumF2 r (q a x)=(32*π^2)*density r a x := by unfold density;field_simp [pi_ne_zero]
  simp_rw [E];rw [integral_const_mul,unit_charge hr];field_simp [hg.ne'] <;>ring
theorem point_source {a : E4} {w : E4→ℝ} (wi : Integrable w) (wc : ContinuousAt w a) :
    Tendsto (fun r ↦∫ x : E4,density r a x*w x) (𝓝[>] (0:ℝ)) (𝓝 (w a)) := by
  apply (boundary_source_recovered (d:=4) (by norm_num) wi wc).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr;simp_rw [←(kernel hr a _).2]
#print axioms kernel
#print axioms yang_mills
#print axioms point_source
end AdS5CFT4.Localization.BPSTDictionary

