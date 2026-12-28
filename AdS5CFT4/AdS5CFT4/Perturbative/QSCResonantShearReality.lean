import AdS5CFT4.Perturbative.QSCAdaptivePairNormalizeAll
import AdS5CFT4.Perturbative.QSCKonishiRealParameters

/-! Actual real physical reflection remains compatible with the
even-integer resonance gauge. The extra skew pairing and the physical
12 pairing are both pure imaginary at even Δ, so their ratio is real.
A lower-weight column shear does not force leaving the physical slice. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
open scoped ComplexConjugate Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

theorem real_row_pair:
    (diagonal (rowFlip kinRealitySign))ᵀ*physicalChi*diagonal (rowFlip kinRealitySign)=physicalChi:=by
  ext i j
  fin_cases i <;>fin_cases j <;>simp [diagonal_transpose,mul_diagonal,diagonal_mul,
    rowFlip,kinRealitySign,mParity,physicalChi,AdS5CFT4.Perturbative.QSC.chi]

theorem conjMat_chi:conjMat physicalChi=physicalChi:=by
  ext i j
  fin_cases i <;>fin_cases j <;>simp [conjMat,physicalChi,AdS5CFT4.Perturbative.QSC.chi]

theorem conjMat_transpose(A:Mat4):conjMat Aᵀ=(conjMat A)ᵀ:=rfl

theorem conjMat_pair(A:Mat4):conjMat (sympPair A)=sympPair (conjMat A):=by
  unfold sympPair
  rw [conjMat_mul,conjMat_mul,conjMat_transpose,conjMat_chi]

theorem actual_pair_reflection(A:Mat4)(d:ℝ):
    sympPair (matrixReflection kinRealitySign d A)=
      diagonal (colFlip d)*conjMat (sympPair A)*diagonal (colFlip d):=by
  unfold matrixReflection
  let R:=diagonal (rowFlip kinRealitySign)
  let C:=diagonal (colFlip d)
  change sympPair (R*conjMat A*C)=C*conjMat (sympPair A)*C
  rw [conjMat_pair]
  unfold sympPair
  rw [transpose_mul,transpose_mul,show Cᵀ=C from diagonal_transpose _]
  calc
    _=C*(conjMat A)ᵀ*(Rᵀ*physicalChi*R)*conjMat A*C:=by noncomm_ring
    _=_:=by rw [real_row_pair];noncomm_ring

theorem colFlip_product(d:ℝ)(i j:Fin 4):
    colFlip d i*colFlip d j=physPhase (kinH d i+kinH d j):=by
  unfold colFlip physPhase
  rw [neg_mul_neg,←Complex.exp_add]
  congr 1
  ring

theorem colFlip_pair12(d:ℝ):colFlip d 1*colFlip d 2= -1:=by
  rw [colFlip_product,show kinH d 1+kinH d 2=1 by simp [kinH] <;> ring]
  simpa [physPhase] using Complex.exp_pi_mul_I

theorem colFlip_pair03(d:ℝ):colFlip d 0*colFlip d 3= -1:=by
  rw [colFlip_product,show kinH d 0+kinH d 3=1 by simp [kinH] <;> ring]
  simpa [physPhase] using Complex.exp_pi_mul_I

theorem phase_even_nat(k:ℕ):physPhase (2*(k:ℂ))=1:=by
  unfold physPhase
  rw [show (Real.pi:ℂ)*I*(2*(k:ℂ))=(k:ℂ)*(2*Real.pi*I) by ring]
  exact Complex.exp_nat_mul_two_pi_mul_I k

theorem colFlip_pair01_even(d:ℝ)(k:ℕ)(D:d=2*(k:ℝ)):
    colFlip d 0*colFlip d 1= -1:=by
  rw [colFlip_product,show kinH d 0+kinH d 1=(d:ℂ)+1 by simp [kinH];ring,D]
  push_cast
  have H:physPhase (2*(k:ℂ)+1)=physPhase (2*(k:ℂ))*physPhase 1:=by
    unfold physPhase
    rw [←Complex.exp_add]
    congr 1
    ring
  rw [H,phase_even_nat,one_mul]
  simpa [physPhase] using Complex.exp_pi_mul_I

theorem colFlip_02_even(d:ℝ)(k:ℕ)(D:d=2*(k:ℝ)):
    colFlip d 0=colFlip d 2:=by
  have H:physPhase (kinH d 0)=physPhase (kinH d 2)*physPhase ((d:ℝ):ℂ):=by
    unfold physPhase
    rw [←Complex.exp_add]
    simp [kinH]
    congr 1
    ring
  have E:physPhase (d:ℂ)=1:=by rw [D];push_cast;exact phase_even_nat k
  rw [E,mul_one] at H
  exact congrArg Neg.neg H

theorem pair_reflected_imag(A:Mat4)(d:ℝ)(i j:Fin 4)
    (C:colFlip d i*colFlip d j= -1)
    (S:sympPair (matrixReflection kinRealitySign d A)=sympPair A):
    conj (sympPair A i j)= -sympPair A i j:=by
  rw [actual_pair_reflection] at S
  have H:=congrArg (fun M:Mat4=>M i j) S
  rw [mul_diagonal,diagonal_mul] at H
  change colFlip d i*conj (sympPair A i j)*colFlip d j=sympPair A i j at H
  rw [show colFlip d i*conj (sympPair A i j)*colFlip d j=
    (colFlip d i*colFlip d j)*conj (sympPair A i j) by ring,C] at H
  linear_combination -H

theorem even_pair_shear_real(A:Mat4)(p0:Vec4)(d:ℝ)(k:ℕ)(D:d=2*(k:ℝ))(e:ℂ)
    (H:sympPair A=resonantPhysicalPair p0 d e)
    (S:sympPair (matrixReflection kinRealitySign d A)=sympPair A):
    conj (e/(sympPair (kinLeading p0 d) 1 2))=e/(sympPair (kinLeading p0 d) 1 2):=by
  have B:=pair_reflected_imag A d 1 2 (colFlip_pair12 d) S
  have E:=pair_reflected_imag A d 0 1 (colFlip_pair01_even d k D) S
  rw [H] at B E
  simp [resonantPhysicalPair] at B E
  rw [map_div₀,E,B,neg_div_neg_eq]

theorem conjMat_pairShear(t:ℂ):conjMat (pairShear t)=pairShear (conj t):=by
  ext i j
  fin_cases i <;>fin_cases j <;>simp [conjMat,pairShear]

theorem pairShear_commutes(C:Vec4)(t:ℂ)(H:C 0=C 2):
    diagonal C*pairShear t=pairShear t*diagonal C:=by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  fin_cases i <;>fin_cases j <;>simp [pairShear,H] <;>ring

theorem even_shear_reflection(A:Mat4)(t:ℂ)(d:ℝ)(k:ℕ)(D:d=2*(k:ℝ))(T:conj t=t):
    matrixReflection kinRealitySign d (A*pairShear t)=
      matrixReflection kinRealitySign d A*pairShear t:=by
  unfold matrixReflection
  rw [conjMat_mul,conjMat_pairShear,T]
  calc
    _=diagonal (rowFlip kinRealitySign)*conjMat A*(pairShear t*diagonal (colFlip d)):=by noncomm_ring
    _=_:=by
      rw [show pairShear t*diagonal (colFlip d)=diagonal (colFlip d)*pairShear t
        from (pairShear_commutes _ _ (colFlip_02_even d k D)).symm]
      noncomm_ring

#print axioms even_pair_shear_real
#print axioms even_shear_reflection
end AdS5CFT4.Perturbative.QSC.MixedQ
