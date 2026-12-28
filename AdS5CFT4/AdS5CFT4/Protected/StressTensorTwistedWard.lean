import AdS5CFT4.Protected.StressTensorNormalization
import AdS5CFT4.Protected.StressTensorWardFactor

/-! # Explicit holomorphic twisted protected correlator and the four-dimensional Ward derivative
On α=1/z, X=Uσ becomes wβ and Y=Uτ/V is −w(1−β)/(1−w).
The actual Gaussian answer has no remaining z-dependence. Every dynamical
addition with the unique Ward prefactor has precisely this same restriction.
The proof of the derivative is local in complex spacetime; the unknown H
needs no regularity off the twisted locus for this conclusion. -/
noncomputable section
namespace AdS5CFT4.Protected.Ward2222
open Filter StressWick
open scoped Topology
def candidate (h:ℂ→ℂ→ℂ) (invC z w a b:ℂ) :=
  free invC ((z*w)*(a*b)) ((z*w)/((1-z)*(1-w))*((1-a)*(1-b)))+
    pref z w a b*h z w

theorem twisted_value (H:ℂ→ℂ→ℂ) (invC:ℂ) {z w:ℂ} (hz:z≠0) (hz1:z≠1) (hw:w≠1) (b:ℂ) :
    candidate H invC z w z⁻¹ b=free invC (w*b) (-(w*(1-b)/(1-w))) := by
  rw [candidate,twist_zero H hz,add_zero]
  congr 1
  · field_simp [hz]
  · field_simp [hz,sub_ne_zero.mpr (Ne.symm hz1),sub_ne_zero.mpr (Ne.symm hw)] <;> ring

theorem holomorphic_ward (H:ℂ→ℂ→ℂ) (invC:ℂ) {z w:ℂ} (hz:z≠0) (hz1:z≠1) (hw:w≠1) (b:ℂ) :
    HasDerivAt (fun v=>candidate H invC v w v⁻¹ b) 0 z := by
  apply (hasDerivAt_const z (free invC (w*b) (-(w*(1-b)/(1-w))))).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz,eventually_ne_nhds hz1] with v h0 h1
  exact twisted_value H invC h0 h1 hw b

end AdS5CFT4.Protected.Ward2222
#print axioms AdS5CFT4.Protected.Ward2222.holomorphic_ward
