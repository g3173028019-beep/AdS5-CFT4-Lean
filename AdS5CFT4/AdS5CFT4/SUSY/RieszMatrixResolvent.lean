import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Original matrix resolvent of the finite renormalized radial Hamiltonian
on an arbitrary Hermitian regulated packet. Every spectral chart below
is the actual pointwise Hermitian unitary eigenframe. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators
open scoped Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

abbrev Mat(J:Type*):=Matrix J J ℂ

def shift(H:Mat J)(z:ℂ):Mat J:=z • (1:Mat J)-H

def resolvent(H:Mat J)(z:ℂ):Mat J:=(shift H z)⁻¹

def frame {H:Mat J}(h:H.IsHermitian):Mat J:=h.eigenvectorUnitary

def rotate{H:Mat J}(h:H.IsHermitian)(B:Mat J):Mat J:=star (frame h)*B*frame h

def unrotate{H:Mat J}(h:H.IsHermitian)(B:Mat J):Mat J:=frame h*B*star (frame h)

lemma frame_left{H:Mat J}(h:H.IsHermitian):star (frame h)*frame h=1:=
  Unitary.coe_star_mul_self h.eigenvectorUnitary

lemma frame_right{H:Mat J}(h:H.IsHermitian):frame h*star (frame h)=1:=
  Unitary.coe_mul_star_self h.eigenvectorUnitary

lemma rotate_mul{H:Mat J}(h:H.IsHermitian)(A B:Mat J):
    rotate h (A*B)=rotate h A*rotate h B:=by
  unfold rotate
  calc
    _=(star (frame h)*A)*(frame h*star (frame h))*(B*frame h):=by
      rw [frame_right,mul_one];noncomm_ring
    _=_:=by noncomm_ring

lemma rotate_unrotate{H:Mat J}(h:H.IsHermitian)(A:Mat J):
    rotate h (unrotate h A)=A:=by
  unfold rotate unrotate
  calc
    _=(star (frame h)*frame h)*A*(star (frame h)*frame h):=by noncomm_ring
    _=_:=by rw [frame_left,one_mul,mul_one]

lemma unrotate_rotate{H:Mat J}(h:H.IsHermitian)(A:Mat J):
    unrotate h (rotate h A)=A:=by
  unfold rotate unrotate
  calc
    _=(frame h*star (frame h))*A*(frame h*star (frame h)):=by noncomm_ring
    _=_:=by rw [frame_right,one_mul,mul_one]

lemma rotate_injective{H:Mat J}(h:H.IsHermitian):Function.Injective (rotate h):=by
  intro A B E
  exact (unrotate_rotate h A).symm.trans (congrArg (unrotate h) E |>.trans (unrotate_rotate h B))

lemma rotate_one{H:Mat J}(h:H.IsHermitian):rotate h 1=1:=by
  unfold rotate
  rw [mul_one,frame_left]

lemma rotate_smul{H:Mat J}(h:H.IsHermitian)(q:ℂ)(A:Mat J):
    rotate h (q • A)=q • rotate h A:=by
  unfold rotate
  rw [Matrix.mul_smul,Matrix.smul_mul]

lemma rotate_H{H:Mat J}(h:H.IsHermitian):
    rotate h H=diagonal (fun i=>(h.eigenvalues i:ℂ)):=by
  simpa only [rotate,frame,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,
    Unitary.conjStarAlgAut_star_apply] using h.conjStarAlgAut_star_eigenvectorUnitary

lemma actual_shift{H:Mat J}(h:H.IsHermitian)(z:ℂ):
    rotate h (shift H z)=diagonal (fun i=>z-(h.eigenvalues i:ℂ)):=by
  unfold shift rotate
  rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,frame_left,←rotate,rotate_H]
  ext i j
  by_cases Q:i=j
  · subst j;simp
  · simp [Matrix.one_apply,Matrix.diagonal_apply,Q]

theorem actual_det{H:Mat J}(h:H.IsHermitian)(z:ℂ)(G:∀i,z≠(h.eigenvalues i:ℂ)):
    (shift H z).det≠0:=by
  have E:(rotate h (shift H z)).det≠0:=by
    rw [actual_shift h z, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>sub_ne_zero.mpr (G i))
  intro W
  apply E
  simp [rotate,Matrix.det_mul,W]

theorem actual_resolvent{H:Mat J}(h:H.IsHermitian)(z:ℂ)(G:∀i,z≠(h.eigenvalues i:ℂ)):
    rotate h (resolvent H z)=diagonal (fun i=>(z-(h.eigenvalues i:ℂ))⁻¹):=by
  let D:=diagonal (fun i=>(z-(h.eigenvalues i:ℂ))⁻¹)
  have W:shift H z*unrotate h D=1:=by
    apply rotate_injective h
    rw [rotate_mul,rotate_unrotate,actual_shift,rotate_one,diagonal_mul_diagonal]
    have E:(fun i=>(z-(h.eigenvalues i:ℂ))*(z-(h.eigenvalues i:ℂ))⁻¹)=(fun _=>1):=by
      funext i
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (G i))
    rw [E,diagonal_one]
  unfold resolvent
  rw [Matrix.inv_eq_right_inv W,rotate_unrotate]

#print axioms actual_det
#print axioms actual_resolvent
end AdS5CFT4.SUSY.Riesz
