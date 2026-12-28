import AdS5CFT4.Gauge.ShearAction
import AdS5CFT4.Gauge.ShearDirichlet
import AdS5CFT4.Gauge.ShearPlaneCFT
import AdS5CFT4.Gauge.D3StressMatch

/-! # Direct graviton–stress normalization without an anomaly conversion

Take a boundary source independent of x₁,x₂, so the **two-index**, single
helicity metric shear couples to exactly T₁₂. In this channel (i) the radial
momentum is the derivative of the original Euclidean Einstein action density;
(ii) its bulk kernel has the actual Dirichlet trace and solves the Einstein
shear equation; (iii) integration of the **full** four-dimensional stress
shape over those same two directions is explicit. Equating the two separated
linear responses is the remaining holographic generating-functional input.
We do not claim this duality identification or any finite-rank quantum
bulk term follows from classical field theory alone. -/
noncomputable section
namespace AdS5CFT4.Gauge.DirectStress
open Real Filter MeasureTheory ShearPlane ShearGeometry
open scoped Topology

/-- True coordinate first and second jets of a Dirichlet shear. -/
def kernelJet (z t u : ℝ) : Jet where
  b := exp (K z t u)
  w := -1/z
  v := 1/z^2
  pt := deriv (fun w => K z w u) t
  pu := deriv (fun w => K z t w) u
  pz := deriv (fun w => K w t u) z
  ptt := deriv (deriv (fun w => K z w u)) t
  puu := deriv (deriv (fun w => K z t w)) u
  pzz := deriv (deriv (fun w => K w t u)) z

theorem anisotropic_solution {z : ℝ} (hz : 0<z) (t u : ℝ) :
    ric (kernelJet z t u) 1=ric (kernelJet z t u) 2 := by
  have a := anisotropic_einstein (kernelJet z t u) (exp_pos _) hz rfl
  have h := kernel_einstein hz t u
  apply sub_eq_zero.mp
  rw [a]
  dsimp only [kernelJet]
  linear_combination -h

/-- W=−S_E with the UV boundary at its *lower* endpoint gives the positive
radial-z momentum. No local boundary counterterm has support at (t,u)≠0. -/
def normalGenerating (L G z t u : ℝ) :=
  canonical L G z (kernelJet z t u) (deriv (fun w => K w t u) z)

theorem gravity_limit {L G : ℝ} (hL : 0<L) (hg : 0<G) (t u : ℝ) (h : 0<t^2+u^2) :
    Tendsto (fun z => normalGenerating L G z t u) (𝓝[>] 0)
       (𝓝 (L^3/(2*π^2*G*(t^2+u^2)^3))) := by
  have f := (normal_response t u h).const_mul (L^3/(16*π*G))
  have e : (fun z => normalGenerating L G z t u) =ᶠ[𝓝[>] 0]
      fun z => L^3/(16*π*G)*(deriv (fun w => K w t u) z/z^3) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact canonical_eq hL hg hz (kernelJet z t u) (exp_pos _) rfl rfl _
  have key : L^3/(16*π*G)*(8/(π*(t^2+u^2)^3))=L^3/(2*π^2*G*(t^2+u^2)^3) := by
    field_simp [pi_ne_zero,hg.ne',h.ne']; ring
  rw [←key]; exact f.congr' e.symm

/-- One actual separated response determines C_T, without imposing any
4d anomaly Ward identity. Its sufficiency follows from the conformal form. -/
theorem identify_CT {L G : ℝ} (hL : 0<L) (hg : 0<G) (C : ℝ) (t u : ℝ) (h : 0<t^2+u^2)
    (dictionary : Tendsto (fun z => normalGenerating L G z t u) (𝓝[>] 0)
      (𝓝 (∫ p : ℝ×ℝ, TT.stressKernel C (position t u p) 1 2 1 2))) :
    C = 5*L^3/(π^3*G) := by
  have e := tendsto_nhds_unique dictionary (gravity_limit hL hg t u h)
  rw [projected_CFT _ _ _ h] at e
  field_simp [pi_ne_zero,hg.ne',h.ne'] at e ⊢
  linear_combination e/2

/-- Flux-normalized *graviton two-point function* compared directly with
actual free SU(N) Gaussian shear (no c-to-C_T conversion input). -/
theorem compare_free {gs α L G10 G5 r : ℝ} (hg : 0<gs) (hα : 0<α)
    (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) (hr : 0<r) (N : ℕ) (hN : 0<N)
    (quantized : AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r = (2*π)^4*α^2*N)
    (iib : 16*π*G10 = (2*π)^7*gs^2*α^4)
    (reduced : AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)
    (C t u : ℝ) (h : 0<t^2+u^2)
    (dictionary : Tendsto (fun z => normalGenerating L G5 z t u) (𝓝[>] 0)
      (𝓝 (∫ p : ℝ×ℝ, TT.stressKernel C (position t u p) 1 2 1 2))) :
    C=10*(N:ℝ)^2/π^4 ∧ ∀ s : ℝ, s≠0 → C -
      2*s^8*FreeWeyl.freeMultipletShear (Anomaly.adjointDim N) s = 10/π^4 := by
  have c := identify_CT hL h5 _ _ _ h dictionary
  have g := AdS5CFT4.Moduli.D3_five_newton_factor hg hα hL h10 h5 hr N quantized iib reduced
  have convert : C=10*(N:ℝ)^2/π^4 := by
    rw [c]; field_simp [pi_ne_zero,h5.ne'] at g ⊢
    linear_combination 5*g/4
  refine ⟨convert,fun s hs => ?_⟩
  rw [convert,FreeWeyl.su_free_CT N hN s hs]; ring

#print axioms identify_CT
#print axioms compare_free
end AdS5CFT4.Gauge.DirectStress
