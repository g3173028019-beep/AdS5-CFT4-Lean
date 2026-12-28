import AdS5CFT4.SUSY.ThermalSourceNonresonant
/-! Literal aggregate two- and three-frequency measurements determine
the magnitudes of all off-diagonal entries and the full complex directed
triangle products whenever the first ordered transition is nonzero and
nonresonant. Actual Boltzmann factors are positive and cancel exactly. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalSourceTomography
open Real Complex Filter Set
open scoped Topology ComplexConjugate

structure MeasuredEq(S:Spectrum)(A B:Operator S):Prop where
  pair:ThermalLehmann.spectralMass (twoData S A)=ThermalLehmann.spectralMass (twoData S B)
  triple:ThermalTriple.rawSpectralWeight (threeData S A)=ThermalTriple.rawSpectralWeight (threeData S B)

theorem measured_pair_norm(S:Spectrum)(A B:Operator S)(M:MeasuredEq S A B)(i j:ℕ)(N:i≠j):
    ‖A.matrix i j‖=‖B.matrix i j‖:=by
  have E:=congrFun M.pair (S.energy j-S.energy i)
  rw [actual_pair_fiber S A i j N,actual_pair_fiber S B i j N] at E
  have P:(partition S)≠0:=(partition_pos S).ne'
  have Q:Real.exp (-S.beta*S.energy i)≠0:=(Real.exp_pos _).ne'
  have F:‖A.matrix i j‖^2=‖B.matrix i j‖^2:=by
    apply mul_left_cancel₀ Q
    exact (div_left_inj₀ P).mp E
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp F

theorem measured_triangle(S:Spectrum)(A B:Operator S)(M:MeasuredEq S A B)(i j k:ℕ)(N:i≠j):
    A.matrix i j*A.matrix j k*A.matrix k i=B.matrix i j*B.matrix j k*B.matrix k i:=by
  have E:=congrFun (congrFun M.triple (S.energy j-S.energy i)) (S.energy k-S.energy j)
  rw [actual_triangle_fiber S A i j k N,actual_triangle_fiber S B i j k N] at E
  have P:(partition S:ℂ)≠0:=by exact_mod_cast (partition_pos S).ne'
  have Q:(Real.exp (-S.beta*S.energy i):ℂ)≠0:=by exact_mod_cast (Real.exp_pos _).ne'
  apply mul_left_cancel₀ Q
  have W:=(div_left_inj₀ P).mp E
  calc
    _=(Real.exp (-S.beta*S.energy i):ℂ)*A.matrix i j*A.matrix j k*A.matrix k i:=by ring
    _=_:=W
    _=_:=by ring

theorem measured_anchor_diagonal(S:Spectrum)(A B:Operator S)(M:MeasuredEq S A B):
    A.matrix 0 0=B.matrix 0 0:=by
  have T:=measured_triangle S A B M 1 0 0 (by decide)
  have H:=measured_pair_norm S A B M 0 1 (by decide)
  have L:A.matrix 1 0*A.matrix 0 1=B.matrix 1 0*B.matrix 0 1:=by
    rw [A.hermitian 0 1,B.hermitian 0 1,mul_comm (conj _),mul_comm (conj _)]
    rw [Complex.mul_conj',Complex.mul_conj',H]
  have N:A.matrix 1 0*A.matrix 0 1≠0:=by
    apply mul_ne_zero
    · rw [A.hermitian 0 1]
      exact (map_ne_zero (starRingEnd ℂ)).mpr (A.anchor 1 (by decide))
    · exact A.anchor 1 (by decide)
  apply mul_left_cancel₀ N
  calc
    _=A.matrix 1 0*A.matrix 0 0*A.matrix 0 1:=by ring
    _=_:=T
    _=(B.matrix 1 0*B.matrix 0 1)*B.matrix 0 0:=by ring
    _=_:=by rw [←L]

#print axioms measured_pair_norm
#print axioms measured_triangle
#print axioms measured_anchor_diagonal
end AdS5CFT4.SUSY.ThermalSourceTomography
