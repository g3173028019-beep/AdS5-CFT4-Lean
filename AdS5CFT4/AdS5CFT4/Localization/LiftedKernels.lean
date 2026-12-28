import AdS5CFT4.Localization.LiftedMeasured
import AdS5CFT4.Localization.DInstantonProjection
/-! # Actual embedding-fermion sources select the 10d multipoles
Compare independently differentiated gauge Berezin and bulk Green
fields at the level of the two controlled angular partial waves. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LiftedKernels
open AdS5CFT4.Protected.Witten AdS5CFT4.Moduli DInstantonProduct DInstantonBoundary
open DInstantonProjection LiftedMeasured InstantonChiSphere InstantonJointShell
def firstJet (a x:E4) (ρ:ℝ) (ν ω:FiveSphere):=deriv (profile ρ (A a x ρ) (ρ*cosAngle ω ν)) 0
def secondJet (a x:E4) (ρ:ℝ) (ν ω:FiveSphere):=deriv (deriv (profile ρ (A a x ρ) (ρ*cosAngle ω ν))) 0/2
theorem two_sources (a x:E4) {ρ:ℝ} (h:0<ρ) (ν:FiveSphere):
    Tendsto (fun m:ℕ ↦V₁ (m+1) ρ (firstJet a x ρ ν) ν/(1/6)) atTop (𝓝 (8*ρ^5/(A a x ρ)^5)) ∧
    Tendsto (fun m:ℕ ↦V₂ (m+1) ρ (secondJet a x ρ ν) ν/(5/144)) atTop (𝓝 (40*ρ^6/(A a x ρ)^6)) := by
  have E:=measured_KK h 0 a x ν
  unfold DInstantonProjection.measure at E;simp only [angular_exact h] at E
  have L:=((large h (firstJet a x ρ ν) ν).1).div_const (1/6)
  have Q:=((large h (secondJet a x ρ ν) ν).2).div_const (5/144)
  have P₁:angle (fun ω ↦firstJet a x ρ ν ω*cosAngle ω ν)/(1/6)=8*ρ^5/(A a x ρ)^5 := by
    rw [←E.1];unfold angle
    have e:(fun s:FiveSphere ↦firstJet a x ρ ν s*cosAngle s ν)=
       fun s ↦cosAngle s ν*deriv (profile ρ (A a x ρ) (ρ*cosAngle s ν)) 0 := by funext s;exact mul_comm _ _
    rw [e]
  have P₂:angle (fun ω ↦secondJet a x ρ ν ω*(cosAngle ω ν^2-1/6))/(5/144)=40*ρ^6/(A a x ρ)^6 := by
    rw [←E.2];unfold angle
    have e:(fun s:FiveSphere ↦secondJet a x ρ ν s*(cosAngle s ν^2-1/6))=
       fun s ↦(cosAngle s ν^2-1/6)*(deriv (deriv (profile ρ (A a x ρ) (ρ*cosAngle s ν))) 0/2) := by funext s;exact mul_comm _ _
    rw [e]
  rw [P₁] at L;rw [P₂] at Q;exact ⟨L,Q⟩
#print axioms two_sources
end AdS5CFT4.Localization.LiftedKernels



