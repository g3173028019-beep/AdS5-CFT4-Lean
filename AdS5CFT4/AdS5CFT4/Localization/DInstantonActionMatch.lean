import AdS5CFT4.Localization.DInstantonActionIR
import AdS5CFT4.Localization.DInstantonActionCore
/-! # From the ten-dimensional BPS action to the local Yang--Mills instanton action
The physical inputs are the BPS surface reduction and the unit RR charge.
No D(−1) tension is inserted. The UV, IR and linking-core contributions
are integrals of the same ten-dimensional field, with the first tested
against an arbitrary bounded measurable boundary function. -/
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DInstantonActionMatch
open AdS5CFT4.Protected.Witten AdS5CFT4.Moduli DInstantonProduct DInstantonBPS
open DInstantonCoordinates DInstantonLink DInstantonActionCore DInstantonActionIR
/-- The unit quantized RR source in the dimensionless radius-one geometry, and the
independent supergravity action prefactor in the conventions of hep-th/9807033, §6. -/
def quantum (L α:ℝ):=3*α^4/(π^4*L^8)
def pref (L α:ℝ):=L^8/α^4
def gs (y:ℝ):=y^2/(4*π)
def YM (y ρ:ℝ) (a x:E4):=BPSTConnection.sumF2 ρ (BPSTDictionary.q a x)/(4*y^2)
private theorem qpos {L α:ℝ} (H:0<L) (V:0<α):0<quantum L α:=by unfold quantum;positivity
private theorem coupling {y:ℝ} (Y:0<y):0<gs y:=by unfold gs;positivity
theorem normalized {L α g:ℝ} (H:0<L) (V:0<α) (G:0<g):
    pref L α*(2*π^5*quantum L α/(3*g))=2*π/g := by
  unfold pref quantum;field_simp [pi_ne_zero,H.ne',V.ne',G.ne'] <;>ring
theorem microscopic {y:ℝ} (Y:0<y) (ρ:ℝ) (a x:E4):
    YM y ρ a x=(2*π/gs y)*BPSTDictionary.density ρ a x := by
  unfold YM gs BPSTDictionary.density;field_simp [Y.ne',pi_ne_zero] <;>ring
/-- More than total action equality: the absolute action densities match as a
weak measure on the *entire* four-dimensional boundary after actual S⁵ integration. -/
theorem weak_density {L α y ρ K:ℝ} (H:0<L) (V:0<α) (Y:0<y) (R:0<ρ) (a:E4) (ν:FiveSphere)
    (f:E4→ℝ) (M:Measurable f) (B:∀x,|f x|≤K):
    Tendsto (fun z ↦pref L α*actualSlice (gs y) (quantum L α) ρ a ν f z)
      (𝓝[>] 0) (𝓝 (∫x:E4,f x*YM y ρ a x)) := by
  have T:=(boundary (coupling Y) (qpos H V).le R a ν f M B).const_mul (pref L α)
  have e (x:E4):f x*YM y ρ a x=(2*π/gs y)*(f x*BPSTDictionary.density ρ a x):=by rw [microscopic Y];ring
  simp_rw [e];rw [integral_const_mul,←normalized H V (coupling Y),mul_assoc];exact T
def core (g c ρ:ℝ) (a:E4) (ν:FiveSphere) (r:ℝ):=
  let src:=point a ρ ν
  ∫n:Nine,-normal src r n/field src g c (ray src r n) ∂surface
/-- Positive BPS boundary action on the z=ε, z=1/ε, and radius-ε
linking boundaries. The uncut x and internal angular integrals are done first. -/
def regulated (L α g ρ:ℝ) (a:E4) (ν:FiveSphere) (ε:ℝ) :=
  let c:=quantum L α
  pref L α*|actualSlice g c ρ a ν (fun _ ↦1) ε-
    actualSlice g c ρ a ν (fun _ ↦1) ε⁻¹-c*core g c ρ a ν ε|
theorem bps_action {L α g ρ:ℝ} (H:0<L) (V:0<α) (G:0<g) (R:0<ρ) (a:E4) (ν:FiveSphere):
    Tendsto (regulated L α g ρ a ν) (𝓝[>] 0) (𝓝 (2*π/g)) := by
  let c:=quantum L α
  have C:0<c:=qpos H V
  have B:∀x:E4,|(fun _ :E4 ↦(1:ℝ)) x|≤1:=by simp
  have U:=boundary G C.le R a ν (fun _ ↦1) measurable_const B
  simp only [one_mul,BPSTDictionary.unit_charge R,mul_one] at U
  have I:=(infinity G C.le R a ν (fun _ ↦1) B).comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  have A:0<s (point a ρ ν):=by rw [transverse_size];positivity
  have D:Tendsto (core g c ρ a ν) (𝓝[>] 0) (𝓝 0):=inner_zero A G C
  have T:=(((U.sub I).sub (D.const_mul c)).abs).const_mul (pref L α)
  simp only [mul_zero,sub_zero,abs_of_pos (show 0<2*π^5*c/(3*g) by positivity)] at T
  rw [←normalized H V G];exact T
theorem equal_gauge_action {L α y ρ:ℝ} (H:0<L) (V:0<α) (Y:0<y) (R:0<ρ) (a:E4) (ν:FiveSphere):
    Tendsto (regulated L α (gs y) ρ a ν) (𝓝[>] 0) (𝓝 (∫ x:E4,YM y ρ a x)) ∧
    (∫x:E4,YM y ρ a x)=8*π^2/y^2 := by
  have E:(∫x:E4,YM y ρ a x)=2*π/gs y:=by simp_rw [microscopic Y];rw [integral_const_mul,BPSTDictionary.unit_charge R,mul_one]
  rw [E];exact ⟨bps_action H V (coupling Y) R a ν,by unfold gs;field_simp [Y.ne',pi_ne_zero] <;>ring⟩
#print axioms weak_density
#print axioms equal_gauge_action
end AdS5CFT4.Localization.DInstantonActionMatch
