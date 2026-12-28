import AdS5CFT4.SUSY.FiniteSchurNormalized
import Mathlib.Analysis.Matrix.Spectrum
/-! Starting from a literal arbitrary finite Hermitian packet in
an orthonormal frame with one selected seed, construct the
complement spectral frame by an actual unitary that fixes the seed.
No assumption of a diagonal complementary block in the original
physical frame is necessary. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]
abbrev HMat(I:Type*):=Matrix (Option I) (Option I) ℂ

def seedLift(U:Matrix I I ℂ):HMat I
  | none,none=>1
  | none,some _=>0
  | some _,none=>0
  | some i,some j=>U i j

lemma seedLift_mul(U V:Matrix I I ℂ):seedLift (U*V)=seedLift U*seedLift V:=by
  ext i j
  cases i <;>cases j <;>simp [seedLift,Matrix.mul_apply,Fintype.sum_option]
lemma seedLift_one:seedLift (1:Matrix I I ℂ)=1:=by
  ext i j
  cases i <;>cases j <;>simp [seedLift,Matrix.one_apply]
lemma seedLift_star(U:Matrix I I ℂ):seedLift (star U)=star (seedLift U):=by
  ext i j
  cases i <;>cases j <;>simp [seedLift,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]

def comp(H:HMat I):Matrix I I ℂ:=fun i j=>H (some i) (some j)
lemma comp_hermitian{H:HMat I}(h:H.IsHermitian):(comp H).IsHermitian:=by
  ext i j
  exact congrFun (congrFun h (some i)) (some j)
def compU(H:HMat I)(h:H.IsHermitian):Matrix I I ℂ:=(comp_hermitian h).eigenvectorUnitary
def compE(H:HMat I)(h:H.IsHermitian):I→ℝ:=(comp_hermitian h).eigenvalues
def W(H:HMat I)(h:H.IsHermitian):HMat I:=seedLift (compU H h)
def rotated(H:HMat I)(h:H.IsHermitian):HMat I:=star (W H h)*H*W H h

lemma W_left(H:HMat I)(h:H.IsHermitian):star (W H h)*W H h=1:=by
  rw [W,←seedLift_star,←seedLift_mul]
  change seedLift ((star ((comp_hermitian h).eigenvectorUnitary:Matrix.unitaryGroup I ℂ):Matrix I I ℂ)*
    ((comp_hermitian h).eigenvectorUnitary:Matrix I I ℂ))=1
  rw [Unitary.coe_star_mul_self,seedLift_one]
lemma W_right(H:HMat I)(h:H.IsHermitian):W H h*star (W H h)=1:=by
  rw [W,←seedLift_star,←seedLift_mul]
  change seedLift (((comp_hermitian h).eigenvectorUnitary:Matrix I I ℂ)*
    (star ((comp_hermitian h).eigenvectorUnitary:Matrix.unitaryGroup I ℂ):Matrix I I ℂ))=1
  rw [←Unitary.coe_star,Unitary.coe_mul_star_self,seedLift_one]
lemma rotated_none(H:HMat I)(h:H.IsHermitian):rotated H h none none=H none none:=by
  simp [rotated,W,seedLift,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.mul_apply,Fintype.sum_option]
lemma rotated_some(H:HMat I)(h:H.IsHermitian)(i j:I):
    rotated H h (some i) (some j)=(star (compU H h)*comp H*compU H h) i j:=by
  simp [rotated,W,seedLift,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.mul_apply,Fintype.sum_option,comp]
lemma rotated_comp_diagonal(H:HMat I)(h:H.IsHermitian)(i j:I):
    rotated H h (some i) (some j)=if i=j then (compE H h i:ℂ) else 0:=by
  rw [rotated_some]
  have E:star (compU H h)*comp H*compU H h=Matrix.diagonal (fun i=>(compE H h i:ℂ)):=by
    simpa only [compU,compE,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,Unitary.conjStarAlgAut_star_apply] using
      (comp_hermitian h).conjStarAlgAut_star_eigenvectorUnitary
  rw [E,Matrix.diagonal_apply]

lemma rotated_hermitian(H:HMat I)(h:H.IsHermitian):(rotated H h).IsHermitian:=by
  change star (rotated H h)=rotated H h
  have E:star H=H:=h
  simp [rotated,star_mul,E,mul_assoc]

def seedEnergy(H:HMat I):ℝ:=(H none none).re
def measuredCoupling(H:HMat I)(h:H.IsHermitian)(i:I):ℂ:=rotated H h (some i) none
lemma seedEnergy_read(H:HMat I)(h:H.IsHermitian):(seedEnergy H:ℂ)=H none none:=by
  have E:star (H none none)=H none none:=congrFun (congrFun h none) none
  apply Complex.ext
  · rfl
  · have J:=congrArg Complex.im E
    rw [Complex.star_def,Complex.conj_im] at J
    change 0=(H none none).im
    linarith

theorem actual_rotated_packet(H:HMat I)(h:H.IsHermitian):
    rotated H h=packet (seedEnergy H) (compE H h) (measuredCoupling H h):=by
  ext i j
  cases i <;>cases j
  · rw [rotated_none,packet,seedEnergy_read H h]
  · rename_i j
    have K:=congrFun (congrFun (rotated_hermitian H h) none) (some j)
    change star (rotated H h (some j) none)=rotated H h none (some j) at K
    exact K.symm
  · rfl
  · exact rotated_comp_diagonal H h _ _

#print axioms W_left
#print axioms W_right
#print axioms actual_rotated_packet
end AdS5CFT4.SUSY.FiniteSchur
