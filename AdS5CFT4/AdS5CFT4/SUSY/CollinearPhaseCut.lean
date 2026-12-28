import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import AdS5CFT4.Perturbative.CuspColor
/-! # Absolute two-body timelike phase-space and colour factor
After the spatial momentum constraint in the 4d two-particle rest frame,
the radial mass-shell integrand is r²/(4r²). Use a genuine symmetric
finite-width representative of δ(M−2r). The azimuth measure is 2π,
and x=(1+cos θ)/2 introduces the exact factor 2. The cut numerator
2g²C_A is the tree gauge amplitude normalization; the CP3 SU(N)
adjoint double commutator independently gives C_A=N. -/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCut
def radial(M e:ℝ):ℝ:=1/(2*e)*(∫r in (M-e)/2..(M+e)/2,r^2/(4*r^2))
theorem shell {M e:ℝ}(he:0<e)(hm:e<M):radial M e=1/8:=by
  have L:(M-e)/2≤(M+e)/2:=by linarith
  have H:(∫r in (M-e)/2..(M+e)/2,r^2/(4*r^2))=∫r in (M-e)/2..(M+e)/2,(1/4:ℝ):=by
    apply intervalIntegral.integral_congr;intro r hr
    rw [Set.uIcc_of_le L] at hr
    have R:0<r:=by linarith [hr.1]
    dsimp only;field_simp [R.ne']
  unfold radial;rw [H,intervalIntegral.integral_const];simp only [smul_eq_mul];field_simp [he.ne'];ring
def phaseCos(M e:ℝ):ℝ:=2*π/(2*π)^2*radial M e
def phaseX(M e:ℝ):=2*phaseCos M e
theorem shell_phase {M e:ℝ}(he:0<e)(hm:e<M):phaseX M e=1/(8*π):=by
  unfold phaseX phaseCos;rw [shell he hm];field_simp [pi_ne_zero] <;>ring
def a(g N:ℝ):ℝ:=g^2*N/(4*π^2)
theorem sewing {M e:ℝ}(he:0<e)(hm:e<M)(g N:ℝ):
    2*g^2*N/(2*π)*phaseX M e=a g N/2:=by
  rw [shell_phase he hm];unfold a;field_simp [pi_ne_zero];ring
open AdS5CFT4.Perturbative.NullCusp in
theorem true_colour {N:ℕ}(h:0<N)(A:M N)(hA:A.trace=0):doubleComm A=(N:ℝ) • A:=
  adjoint_color h A hA
#print axioms shell
#print axioms sewing
end AdS5CFT4.SUSY.CollinearCut
