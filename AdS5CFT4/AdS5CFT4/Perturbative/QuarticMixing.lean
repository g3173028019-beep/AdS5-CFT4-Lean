import AdS5CFT4.Perturbative.QuarticSpectrum

/-! # Finite-rank trace joining and a nonzero gauge-theory eigenoperator

For two distinct colors X=Eᵢⱼ, Z=Eⱼᵢ both matrices are traceless. On that
configuration the quartic Konishi descendant evaluates to -1. Consequently the
eigenoperator does not vanish in rank ≥2, even on the traceless slice. The
free U(1) at rank one is not spuriously assigned an anomalous state. -/
namespace AdS5CFT4.Perturbative
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

noncomputable def readAt (X Z : Mat ι R) : Pol ι R →+* R :=
  MvPolynomial.eval (fun c => if c.1 then Z c.2.1 c.2.2 else X c.2.1 c.2.2)

noncomputable def valueWord (X Z : Mat ι R) : Word → Mat ι R
  | [] => 1
  | f::w => (if f then Z else X) * valueWord X Z w

theorem word_at (X Z : Mat ι R) (w : Word) :
    (word w : Mat ι (Pol ι R)).map (readAt X Z) = valueWord X Z w := by
  induction w with
  | nil => simp [word,valueWord]
  | cons f w h =>
    have L : (letter f : Mat ι (Pol ι R)).map (readAt X Z) = if f then Z else X := by
      apply Matrix.ext
      intro a b
      cases f <;> simp [readAt, letter]
    simp [word, valueWord, L, h]

theorem obs_at (X Z : Mat ι R) (w : Word) :
    readAt X Z (obs w) = (valueWord X Z w).trace := by
  rw [obs, AddMonoidHom.map_trace, word_at]

theorem matrix_unit_witness (i j : ι) (h : i≠j) :
    (Matrix.single i j (1:R)).trace = 0 ∧ (Matrix.single j i (1:R)).trace = 0 ∧
    readAt (Matrix.single i j (1:R)) (Matrix.single j i 1)
        (blockFour-alternatingFour) = -1 := by
  constructor
  · exact Matrix.trace_single_eq_of_ne i j 1 h
  constructor
  · exact Matrix.trace_single_eq_of_ne j i 1 h.symm
  rw [map_sub, blockFour, alternatingFour, obs_at, obs_at]
  simp [valueWord, h, h.symm, Matrix.trace_single_eq_same]

theorem quartic_nonzero [Nontrivial R] (i j : ι) (h : i ≠ j) :
    (blockFour : Pol ι R) - alternatingFour ≠ 0 := by
  intro bad
  have w := (matrix_unit_witness (R:=R) i j h).2.2
  rw [bad,map_zero] at w
  simp at w

theorem quartic_zero_at_rank_one (p q : Mat (Fin 1) R) :
    readAt p q (blockFour-alternatingFour) = 0 := by
  rw [map_sub,blockFour,alternatingFour,obs_at,obs_at]
  simp [valueWord, Matrix.trace, Matrix.mul_apply]
  ring

private theorem trace_comm_squared :
    ((comm (letter false) (letter true) : Mat ι (Pol ι R)) *
        comm (letter false) (letter true)).trace = 2*(alternatingFour-blockFour) := by
  let C : Mat ι (Pol ι R) := comm (letter false) (letter true)
  have h : C = word [false,true] - word [true,false] := by simp [C,comm,word]
  calc
    (C*C).trace = (C*(word [false,true]-word [true,false])).trace := congrArg (fun M => (C*M).trace) h
    _ = outSign [false,true] - outSign [true,false] := by rw [mul_sub,Matrix.trace_sub]; simp [C,tr_comm_word]
    _ = _ := by rw [sign_xz,sign_zx]; ring

/-- The join on Tr(XX) Tr(ZZ) gives eight copies of the true single-trace
Konishi polynomial, with no factor N. This is a concrete nonplanar action;
it is nonzero at the traceless rank-two witness above. -/
theorem double_trace_XX_ZZ :
    oneLoop ((obs [false,false] : Pol ι R) * obs [true,true]) =
      8*(blockFour-alternatingFour) := by
  rw [oneLoop_product,oneLoop_channels,oneLoop_channels]
  simp [channel,cuts,grad_obs,word,comm,add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub]
  have h := (trace_comm_squared (ι:=ι) (R:=R))
  simp only [comm,sub_mul,mul_sub,Matrix.trace_sub] at h
  linear_combination -4*h

/-- Distinct cross contractions in (Tr XZ)² have the opposite sign and half the
multiplicity of Tr(XX)Tr(ZZ). -/
theorem double_trace_XZ_XZ :
    oneLoop ((obs [false,true] : Pol ι R) * obs [false,true]) =
      -4*(blockFour-alternatingFour) := by
  rw [oneLoop_product,oneLoop_channels]
  simp [channel,cuts,grad_obs,word,comm,add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub]
  have h := (trace_comm_squared (ι:=ι) (R:=R))
  simp only [comm,sub_mul,mul_sub,Matrix.trace_sub] at h
  linear_combination 2*h

end AdS5CFT4.Perturbative
#print axioms AdS5CFT4.Perturbative.quartic_nonzero
#print axioms AdS5CFT4.Perturbative.double_trace_XX_ZZ
#print axioms AdS5CFT4.Perturbative.double_trace_XZ_XZ
