import AdS5CFT4.SUSY.RadialDuhamelPhysical
import Mathlib.Analysis.Matrix.Spectrum
/-! Use the actual Hermitian unitary eigenframe at a SINGLE
coupling value. The original noncommuting exponential
derivative does not require any differentiability of this
diagonalizing matrix. The two-sided conjugation and transfer
diagonalization are literal finite matrix identities. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open NormedSpace BigOperators Matrix FiniteSchur
open scoped Matrix.Norms.Operator
variable {I:Type*}[Fintype I][DecidableEq I]

def spectralRotate(H:HMat I)(h:H.IsHermitian)(Q:HMat I):HMat I:=
  star (h.eigenvectorUnitary:HMat I)*Q*(h.eigenvectorUnitary:HMat I)

lemma actual_rotate_mul(H:HMat I)(h:H.IsHermitian)(Q R:HMat I):
    spectralRotate H h (Q*R)=spectralRotate H h Q*spectralRotate H h R:=by
  let U:HMat I:=h.eigenvectorUnitary
  have W:U*star U=1:=by
    dsimp [U]
    rw [←Unitary.coe_star,Unitary.coe_mul_star_self]
  change star U*(Q*R)*U=(star U*Q*U)*(star U*R*U)
  calc
    _=(star U*Q)*(U*star U)*(R*U):=by rw [W,mul_one];noncomm_ring
    _=_:=by noncomm_ring

lemma actual_rotate_smul(H:HMat I)(h:H.IsHermitian)(Q:HMat I)(r:ℝ):
    spectralRotate H h (r • Q)=r • spectralRotate H h Q:=by
  unfold spectralRotate
  rw [Matrix.mul_smul,Matrix.smul_mul]

lemma actual_rotate_H(H:HMat I)(h:H.IsHermitian):
    spectralRotate H h H=Matrix.diagonal (fun i=>(h.eigenvalues i:ℂ)):=by
  simpa only [spectralRotate,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,
    Unitary.conjStarAlgAut_star_apply] using h.conjStarAlgAut_star_eigenvectorUnitary

theorem actual_rotate_radial_exp(H:HMat I)(h:H.IsHermitian)(r:ℝ):
    spectralRotate H h (exp (r • H))=
      diagonal (fun i=>(Real.exp (r*h.eigenvalues i):ℂ)):=by
  let U:HMat I:=h.eigenvectorUnitary
  have W:U*star U=1:=by dsimp [U];rw [←Unitary.coe_star,Unitary.coe_mul_star_self]
  have V:star U*U=1:=Unitary.coe_star_mul_self h.eigenvectorUnitary
  let uu:(HMat I)ˣ:=⟨U,star U,W,V⟩
  have J:=Matrix.exp_units_conj' uu (r • H)
  change exp (spectralRotate H h (r • H))=spectralRotate H h (exp (r • H)) at J
  rw [←J,actual_rotate_smul,actual_rotate_H]
  have D:r • diagonal (fun i=>(h.eigenvalues i:ℂ))=
      diagonal (fun i=>((r*h.eigenvalues i:ℝ):ℂ)):=by
    ext i j
    by_cases K:i=j
    · subst j;simp [Complex.real_smul]
    · simp [Matrix.diagonal_apply,K]
  rw [D,Matrix.exp_diagonal]
  simp only [Pi.exp_def,←Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]

#print axioms actual_rotate_mul
#print axioms actual_rotate_radial_exp
end AdS5CFT4.SUSY.RadialDuhamel
