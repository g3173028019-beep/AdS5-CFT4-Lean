import AdS5CFT4.Moduli.D3CoulombTomography
import AdS5CFT4.Protected.AdSRadialDimension
import AdS5CFT4.Moduli.D3Throat

/-! Linearization of the actual warped metric about the D3 throat.
The four parallel components have negative fractional response, the
radial and five angular components have the opposite sign. The
five-dimensional Weyl-shifted trace is consequently not the raw
parallel four-trace. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Mode
open Real BigOperators
def deform (H u ε:ℝ):=H*(1+ε*u)
def parFrac (H u:ℝ):=deriv (fun ε↦(sqrt (deform H u ε))⁻¹) 0/(sqrt H)⁻¹
def transFrac (H u:ℝ):=deriv (fun ε↦sqrt (deform H u ε)) 0/sqrt H
def sphereTrace(H u:ℝ):=∑_:Fin 5,transFrac H u
def rawAdSTrace(H u:ℝ):=(∑_:Fin 4,parFrac H u)+transFrac H u
def shiftedAdSTrace(H u:ℝ):=rawAdSTrace H u+5/3*sphereTrace H u

theorem warp_velocity {H:ℝ} (hp:0<H) (u:ℝ):
    HasDerivAt (fun ε↦sqrt (deform H u ε)) (sqrt H*u/2) 0 ∧
    HasDerivAt (fun ε↦(sqrt (deform H u ε))⁻¹) (-(sqrt H)⁻¹*u/2) 0 :=by
  have d:HasDerivAt (deform H u) (H*u) 0 :=by
    change HasDerivAt (fun ε:ℝ↦H*(1+ε*u)) (H*u) 0
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const u).const_add 1).const_mul H)
  have d0:deform H u 0=H:=by simp [deform]
  have dd:=d.sqrt (by simpa [d0] using hp.ne')
  have hz:Real.sqrt H≠0:=(Real.sqrt_pos.mpr hp).ne'
  have a:HasDerivAt (fun ε↦√(deform H u ε)) (√H*u/2) 0 :=by
    convert dd using 1; rw [d0]; field_simp; rw [Real.sq_sqrt hp.le]; ring
  refine ⟨a,?_⟩
  convert a.inv (by rwa [d0]) using 1; rw [d0]; field_simp <;> ring

theorem metric_perturbation {H:ℝ} (hp:0<H) (s:ℝ) (v w:FourTangent) (u V:D3Transverse):
    HasDerivAt (fun ε↦d3MetricPair (deform H s ε) v w u V)
      (-(sqrt H)⁻¹*s/2*minkowski4 v w + sqrt H*s/2*inner ℝ u V) 0 :=
  ((warp_velocity hp s).2.mul_const _).add ((warp_velocity hp s).1.mul_const _)

theorem traces {H:ℝ} (hp:0<H)(u:ℝ):
    sphereTrace H u=5*u/2 ∧ rawAdSTrace H u= -3*u/2 ∧ shiftedAdSTrace H u=8*u/3 :=by
  have nz:Real.sqrt H≠0:=(sqrt_pos.mpr hp).ne'
  have p:parFrac H u= -u/2 :=by rw [parFrac,(warp_velocity hp u).2.deriv]; field_simp
  have t:transFrac H u=u/2 :=by rw [transFrac,(warp_velocity hp u).1.deriv]; field_simp
  refine ⟨?_,?_,?_⟩ <;> simp [sphereTrace,rawAdSTrace,shiftedAdSTrace,p,t] <;> ring

#print axioms metric_perturbation
#print axioms traces
end AdS5CFT4.Moduli.Multipoles.Mode
