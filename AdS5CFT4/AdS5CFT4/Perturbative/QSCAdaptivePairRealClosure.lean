import AdS5CFT4.Perturbative.QSCResonantShearReality

/-! The physical reflection of the actual real adaptive trial is
retained by the unique pair-fixing shear. The final conventional
constant column normalization has its explicit transformed phases;
it does not introduce arbitrary fitted complex coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
open scoped ComplexConjugate Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

theorem pair_shear_unique(p0:Vec4)(d:ℝ)(e t:ℂ)(M:Mat4)(N:det M≠0)
    (H:sympPair M=resonantPhysicalPair p0 d e)
    (J:sympPair (M*pairShear t)=physicalPair p0 d):
    t=e/(sympPair (kinLeading p0 d) 1 2):=by
  have B:=(resonant_pair_two_ne p0 d e M N H).2
  rw [pairShear_congruence,H] at J
  have E:=congrArg (fun A:Mat4=>A 0 1) J
  simp [physicalPair,resonantPhysicalPair,pairShear,Matrix.mul_apply,Fin.sum_univ_four] at E
  apply (eq_div_iff B).2
  linear_combination -E

theorem physical_pair_leading_imag(p0:Vec4)(d:ℝ)(A:Mat4)
    (H:sympPair A=physicalPair p0 d)
    (S:sympPair (matrixReflection kinRealitySign d A)=sympPair A):
    conj (sympPair (kinLeading p0 d) 0 3)= -sympPair (kinLeading p0 d) 0 3 ∧
      conj (sympPair (kinLeading p0 d) 1 2)= -sympPair (kinLeading p0 d) 1 2:=by
  have X:=pair_reflected_imag A d 0 3 (colFlip_pair03 d) S
  have Y:=pair_reflected_imag A d 1 2 (colFlip_pair12 d) S
  rw [H] at X Y
  simpa [physicalPair] using And.intro X Y

def pairNormalizationSign:Vec4:=![1,1,-1,-1]
def pairedColumnFlip(d:ℝ):Vec4:=fun i=>pairNormalizationSign i*colFlip d i

theorem pair_scale_conj(p0:Vec4)(d:ℝ)
    (A:conj (sympPair (kinLeading p0 d) 0 3)= -sympPair (kinLeading p0 d) 0 3)
    (B:conj (sympPair (kinLeading p0 d) 1 2)= -sympPair (kinLeading p0 d) 1 2)
    (i:Fin 4):
    conj (pairColumnScale p0 d i)=pairNormalizationSign i*pairColumnScale p0 d i:=by
  fin_cases i
  · norm_num [pairColumnScale,pairNormalizationSign]
  · norm_num [pairColumnScale,pairNormalizationSign]
  · change conj (-(sympPair (kinLeading p0 d) 1 2)⁻¹)=
      (-1:ℂ)*(-(sympPair (kinLeading p0 d) 1 2)⁻¹)
    rw [map_neg,map_inv₀,B,neg_inv]
    ring
  · change conj ((sympPair (kinLeading p0 d) 0 3)⁻¹)=
      (-1:ℂ)*(sympPair (kinLeading p0 d) 0 3)⁻¹
    rw [map_inv₀,A,neg_one_mul,neg_inv]

theorem pairedQ_actual_reflection(p0:Vec4)(d:ℝ)(M:Mat4)
    (A:conj (sympPair (kinLeading p0 d) 0 3)= -sympPair (kinLeading p0 d) 0 3)
    (B:conj (sympPair (kinLeading p0 d) 1 2)= -sympPair (kinLeading p0 d) 1 2):
    pairedQ p0 d (matrixReflection kinRealitySign d M)=
      diagonal (rowFlip kinRealitySign)*conjMat (pairedQ p0 d M)*diagonal (pairedColumnFlip d):=by
  ext i j
  simp only [pairedQ,matrixReflection,mul_diagonal,diagonal_mul,conjMat,map_mul,
    pair_scale_conj p0 d A B]
  unfold pairedColumnFlip
  have E:pairNormalizationSign j*pairNormalizationSign j=1:=by fin_cases j <;>simp [pairNormalizationSign]
  calc
    _=(rowFlip kinRealitySign i*conj (M i j)*colFlip d j*pairColumnScale p0 d j) :=by ring
    _=(pairNormalizationSign j*pairNormalizationSign j)*
        (rowFlip kinRealitySign i*conj (M i j)*colFlip d j*pairColumnScale p0 d j):=by rw [E,one_mul]
    _=_:=by ring

theorem adaptive_real_pair_closure {d:ℝ}{X:KonishiUpperData d}{q:ℕ}
    (V:AdaptiveMixed X q)(D:4<d)(Q:ChargeCap d q)
    (R:X.reducedR=(fun w=>chiAction (X.reducedP w)))(R0:X.R=(fun w=>chiAction (X.P w)))
    (F:∀z,0<z.im→V.solution.Q (upperFlip z)=matrixReflection kinRealitySign d (V.solution.Q z)):
    ∃N:AdaptivePairNormalized V D,conj N.shear=N.shear ∧
      (∀z,0<z.im→N.physical.original.Q (upperFlip z)=matrixReflection kinRealitySign d (N.physical.original.Q z))∧
      (∀z,0<z.im→N.physical.Q (upperFlip z)=
        diagonal (rowFlip kinRealitySign)*conjMat (N.physical.Q z)*diagonal (pairedColumnFlip d)):=by
  obtain ⟨N⟩:=adaptive_pair_normalize_all V D Q R R0
  have posI:0<I.im:=by simp
  have FI:upperFlip I=I:=by simp [upperFlip]
  obtain ⟨e,H,E⟩:=adaptive_global_pair_shape V D Q R R0
  have H0:sympPair (V.solution.Q I*pairShear N.shear)=physicalPair (X.reducedP 0) d:=by
    have K:=N.physical.originalPair I posI
    rw [N.shearedOriginal] at K
    exact K
  have T:=pair_shear_unique _ _ e N.shear (V.solution.Q I)
    (mixed_noninteger_det_nonzero V.solution D I posI) (H I posI) H0
  have A:sympPair (matrixReflection kinRealitySign d (V.solution.Q I))=sympPair (V.solution.Q I):=by
    rw [←F I posI,FI]
  have SR:conj N.shear=N.shear:=by
    by_cases Z:∃k:ℕ,d=2*(k:ℝ)
    · obtain ⟨k,K⟩:=Z
      rw [T]
      exact even_pair_shear_real _ _ _ k K e (H I posI) A
    · have K:∀k:ℕ,d≠2*(k:ℝ):=fun k E=>Z ⟨k,E⟩
      rw [N.nonresonantZero K,map_zero]
  have Ref(z:ℂ)(Z:0<z.im):
      N.physical.original.Q (upperFlip z)=matrixReflection kinRealitySign d (N.physical.original.Q z):=by
    rw [N.shearedOriginal]
    change V.solution.Q (upperFlip z)*pairShear N.shear=
      matrixReflection kinRealitySign d (V.solution.Q z*pairShear N.shear)
    rw [F z Z]
    by_cases K:∃k:ℕ,d=2*(k:ℝ)
    · obtain ⟨k,K⟩:=K
      exact (even_shear_reflection _ _ _ k K SR).symm
    · have J:∀k:ℕ,d≠2*(k:ℝ):=fun k Q=>K ⟨k,Q⟩
      rw [N.nonresonantZero J,pairShear_zero,mul_one,mul_one]
  refine ⟨N,SR,Ref,?_⟩
  have P:=physical_pair_leading_imag (X.reducedP 0) d (N.physical.original.Q I)
    (N.physical.originalPair I posI) (by rw [←Ref I posI,FI])
  intro z Z
  rw [N.physical.actual]
  change pairedQ (X.reducedP 0) d (N.physical.original.Q (upperFlip z))=_
  rw [Ref z Z]
  exact pairedQ_actual_reflection _ _ _ P.1 P.2

#print axioms pair_shear_unique
#print axioms adaptive_real_pair_closure
end AdS5CFT4.Perturbative.QSC.MixedQ
