import AdS5CFT4.Moduli.D3IIBBackground
import AdS5CFT4.Protected.D3SchurDictionary
/-! # Normalization of the genuine probe action by the independently checked IIB throat
The radial normal derivative flux and C₄ patch on the wrapped three-sphere
are different calculations of the same canonical five-flux. With the
string D3 tension and independently specified charge quantum the *measured*
coefficient in both DBI+WZ actions is precisely N. Hence J/N in the finite-rank
giant dictionary no longer requires its own flux-normalization hypothesis. -/
noncomputable section
namespace AdS5CFT4.Protected.D3
open Real AdS5CFT4.Moduli AdS5CFT4.Moduli.IIB AdS5CFT4.Perturbative.Penrose
def tension (gs α:ℝ):= ((2*π)^3*gs*α^2)⁻¹
def probeScale (gs α L:ℝ):=2*π^2*tension gs α*L^4

theorem two_fluxes {gs r:ℝ} (hg:0<gs) (hr:0<r) (L:ℝ) :
    gs*magneticFiveFlux gs 0 (L^4) r=
    L^4*(∫ θ in 0..π/2,4*(sin θ)^3*cos θ)*(∫ _ : ℝ in 0..2*π,1)*(2*π^2) := by
  rw [sphere_flux,integrated_five_flux gs 0 (L^4) hr];field_simp [hg.ne'] <;> ring

theorem flux_sets_DBI {gs α L r:ℝ} (hg:0<gs) (hα:0<α) (hr:0<r) (N:ℕ)
    (h:magneticFiveFlux gs 0 (L^4) r=(2*π)^4*α^2*N):probeScale gs α L=N:=by
  have D:=(quantized_flux_iff_charge hg hr 0 (L^4) N).1 h
  unfold probeScale tension;rw [D];field_simp [pi_ne_zero,hg.ne',hα.ne'] <;> ring

theorem dressed_probe_action {gs α L r:ℝ} (hg:0<gs) (hα:0<α) (hr:0<r) (N:ℕ)
    (h:magneticFiveFlux gs 0 (L^4) r=(2*π)^4*α^2*N) (s v:ℝ):
    2*π^2*tension gs α*L^4*sphereL s v=N*sphereL s v ∧
    2*π^2*tension gs α*L^4*adsL s v=N*adsL s v:=
  normalized_action (tension gs α) L N (flux_sets_DBI hg hα hr N h) s v

theorem throat_giants {gs α L r:ℝ} (hg:0<gs) (hα:0<α) (hr:0<r) (n J:ℕ) (hJ:0<J)
    (h:magneticFiveFlux gs 0 (L^4) r=(2*π)^4*α^2*(n+1:ℕ)):
    ((∃ s,SphereBPS ((J:ℝ)/probeScale gs α L) s) ↔
      Gaussian.inner (Exterior.column (n+1) J) (Exterior.column (n+1) J)≠0) ∧
    ((∃ s,AdSBPS ((J:ℝ)/probeScale gs α L) s) ∧ 0<Giant.twoPoint (SymmetricRow.row (n+1) J)):=by
  rw [flux_sets_DBI hg hα hr (n+1) h,Nat.cast_add,Nat.cast_one]
  exact finite_rank_dictionary n J hJ
end AdS5CFT4.Protected.D3
#print axioms AdS5CFT4.Protected.D3.throat_giants
