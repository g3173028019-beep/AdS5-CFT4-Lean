import AdS5CFT4.SUSY.ThermalSourceMeasuredRead
/-! Complete reconstruction of the selected actual Hermitian source up
to independent energy eigenvector phases. A nonvanishing anchor row
gives a canonical phase gauge; measured triangle products, unlike
two-point magnitudes alone, fix every remaining complex entry. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalSourceTomography
open Real Complex Filter Set
open scoped Topology ComplexConjugate

def anchorPhase(S:Spectrum)(A B:Operator S)(i:ℕ):ℂ:=
  if i=0 then 1 else B.matrix 0 i/A.matrix 0 i

lemma phase_zero(S:Spectrum)(A B:Operator S):anchorPhase S A B 0=1:=by simp [anchorPhase]

lemma phase_norm(S:Spectrum)(A B:Operator S)(M:MeasuredEq S A B)(i:ℕ):
    ‖anchorPhase S A B i‖=1:=by
  unfold anchorPhase
  split_ifs with N
  · simp
  · rw [norm_div,measured_pair_norm S A B M 0 i (Ne.symm N)]
    exact div_self (norm_ne_zero_iff.mpr (B.anchor i N))

lemma phase_unit(S:Spectrum)(A B:Operator S)(M:MeasuredEq S A B)(i:ℕ):
    conj (anchorPhase S A B i)*anchorPhase S A B i=1:=by
  rw [mul_comm,Complex.mul_conj',phase_norm S A B M i]
  norm_num

lemma phase_anchor(S:Spectrum)(A B:Operator S)(i:ℕ)(N:i≠0):
    B.matrix 0 i=A.matrix 0 i*anchorPhase S A B i:=by
  unfold anchorPhase
  rw [if_neg N,mul_comm,div_mul_cancel₀ _ (A.anchor i N)]

lemma phase_anchor_reverse(S:Spectrum)(A B:Operator S)(i:ℕ)(N:i≠0):
    B.matrix i 0=conj (anchorPhase S A B i)*A.matrix i 0:=by
  rw [B.hermitian 0 i,phase_anchor S A B i N,map_mul,A.hermitian 0 i]
  ring

theorem actual_entry_gauge(S:Spectrum)(A B:Operator S)(M:MeasuredEq S A B)(i j:ℕ):
    B.matrix i j=conj (anchorPhase S A B i)*A.matrix i j*anchorPhase S A B j:=by
  by_cases I:i=0
  · subst i
    by_cases J:j=0
    · subst j
      rw [phase_zero,map_one,one_mul,mul_one,measured_anchor_diagonal S A B M]
    · rw [phase_zero,map_one,one_mul,←phase_anchor S A B j J]
  · by_cases J:j=0
    · subst j
      rw [phase_zero,mul_one,phase_anchor_reverse S A B i I]
    · have F:=measured_triangle S A B M 0 i j (Ne.symm I)
      rw [phase_anchor S A B i I,phase_anchor_reverse S A B j J] at F
      have N:A.matrix j 0≠0:=by
        rw [A.hermitian 0 j]
        exact (map_ne_zero (starRingEnd ℂ)).mpr (A.anchor j J)
      have E:A.matrix i j=anchorPhase S A B i*B.matrix i j*conj (anchorPhase S A B j):=by
        apply mul_left_cancel₀ (A.anchor i I)
        apply mul_right_cancel₀ N
        calc
          _=(A.matrix 0 i*anchorPhase S A B i)*B.matrix i j*
              (conj (anchorPhase S A B j)*A.matrix j 0):=F
          _=_:=by ring
      calc
        _=(conj (anchorPhase S A B i)*anchorPhase S A B i)*B.matrix i j*
            (conj (anchorPhase S A B j)*anchorPhase S A B j):=by
          rw [phase_unit S A B M i,phase_unit S A B M j,one_mul,mul_one]
        _=conj (anchorPhase S A B i)*(anchorPhase S A B i*B.matrix i j*
              conj (anchorPhase S A B j))*anchorPhase S A B j:=by ring
        _=_:=by rw [←E]

theorem actual_reconstruction(S:Spectrum)(A B:Operator S)(M:MeasuredEq S A B):
    ∃!u:ℕ→ℂ,u 0=1∧(∀i,‖u i‖=1)∧
      ∀i j,B.matrix i j=conj (u i)*A.matrix i j*u j:=by
  refine ⟨anchorPhase S A B,⟨phase_zero S A B,phase_norm S A B M,actual_entry_gauge S A B M⟩,?_⟩
  intro u U
  funext i
  by_cases I:i=0
  · subst i;rw [U.1,phase_zero]
  · have E:=U.2.2 0 i
    rw [U.1,map_one,one_mul] at E
    exact (mul_left_cancel₀ (A.anchor i I) (E.symm.trans (phase_anchor S A B i I)))

#print axioms actual_entry_gauge
#print axioms actual_reconstruction
end AdS5CFT4.SUSY.ThermalSourceTomography
