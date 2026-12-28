import AdS5CFT4.Perturbative.BMNTopology

/-! # Explicit obstruction to isolating planar dynamics on traceless rank two

At J=4 the two positive-gap/collision representatives O₂,₂ and O₀,₄
are identical on every traceless 2×2 configuration by Cayley–Hamilton.
Their two planar outputs are *not* identical there. For the Pauli witness
their difference is −8; the full one-loop output agrees on the quotient and
the exact nonplanar difference therefore restores +16. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN.RankTwo
open Matrix
open AdS5CFT4.Perturbative.BMN
set_option linter.unusedSimpArgs false

abbrev P := Pol (Fin 2) ℂ
abbrev Q := P ⧸ (traceIdeal : Ideal P)
def π : P →+* Q := Ideal.Quotient.mk _
def AZ (f : Bool) : Mat (Fin 2) Q := (letter f : Mat (Fin 2) P).map π

theorem actual_word_z {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (r : ℕ) :
    (word (zs r) : Mat ι (Pol ι R)) = (letter true)^r := by
  induction r with
  | zero => simp [word]
  | succ r ih => simp [zs_succ,word,ih,pow_succ']

theorem universal_two {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (r s : ℕ) :
    (two r s : Pol ι R)= ((letter false*letter true^r)*(letter false*letter true^s) : Mat ι (Pol ι R)).trace := by
  simp [two,obs,twoWord,word_append,word,actual_word_z,Matrix.mul_assoc]

theorem quotient_two (r s : ℕ) :
    π (two r s)=((AZ false*AZ true^r)*(AZ false*AZ true^s)).trace := by
  rw [universal_two,AddMonoidHom.map_trace]
  simp [AZ,Matrix.map_mul,Matrix.map_pow]

theorem trace_AZ (f : Bool) : (AZ f).trace=0 := by
  change ((letter f : Mat (Fin 2) P).map π).trace = 0
  rw [←AddMonoidHom.map_trace]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have e : (letter f : Mat (Fin 2) P).trace = obs [f] := by simp [obs,word]
  rw [e]
  apply Ideal.subset_span
  cases f <;> simp

theorem traceless_square {R : Type*} [CommRing R] (A : Mat (Fin 2) R) (h : A.trace=0) :
    A^2=(-A.det) • 1 := by
  have d : A 1 1= -A 0 0 := by
    have H : A 0 0+A 1 1=0 := by simpa [Matrix.trace,Fin.sum_univ_two] using h
    linear_combination H
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two,d,Matrix.one_apply] <;> ring

theorem same_operators : π (two 0 4) = π (two 2 2) := by
  rw [quotient_two,quotient_two,show (AZ true)^4=((AZ true)^2)^2 by rw [←pow_mul],traceless_square (AZ true) (trace_AZ true)]
  simp [pow_two,Matrix.smul_mul,Matrix.mul_smul]

theorem same_full_action : π (oneLoop (two 0 4)) = π (oneLoop (two 2 2)) :=
  quotient_congr _ _ same_operators

def pauliX : Mat (Fin 2) ℂ := !![0,1;1,0]
def pauliZ : Mat (Fin 2) ℂ := !![1,0;0,-1]

theorem pauli_traces : pauliX.trace=0 ∧ pauliZ.trace=0 := by
  norm_num [pauliX,pauliZ,Matrix.trace,Fin.sum_univ_two]

theorem pauli_sector : readAt pauliX pauliZ (two 0 4)=2 ∧
    readAt pauliX pauliZ (two 1 3)= -2 ∧ readAt pauliX pauliZ (two 2 2)=2 := by
  simp only [eval_two]
  norm_num [pauliX,pauliZ,pow_succ,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]

theorem planar_mismatch : readAt pauliX pauliZ (planarH (twoWord 0 4)-planarH (twoWord 2 2)) = -8 := by
  have c := collision_recurrence (ι:=Fin 2) (R:=ℂ) 3
  have b := bulk_recurrence (ι:=Fin 2) (R:=ℂ) 1 1
  norm_num at c b
  rw [c,b,two_flip 3 1]
  simp [map_sub,map_mul,pauli_sector]
  rw [map_ofNat]
  norm_num

theorem read_kills_ideal (p : P) (hp : p∈traceIdeal) : readAt pauliX pauliZ p=0 := by
  obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp hp
  rw [←h]
  simp [map_add,map_mul,obs_at,valueWord,pauli_traces]

theorem nonplanar_repair :
    readAt pauliX pauliZ (nonplanar (twoWord 0 4)-nonplanar (twoWord 2 2)) = 16 := by
  have F := read_kills_ideal _ (Ideal.Quotient.eq.mp same_full_action)
  change readAt pauliX pauliZ (oneLoop (obs (twoWord 0 4))-oneLoop (obs (twoWord 2 2)))=0 at F
  simp only [planar_and_nonplanar,Fintype.card_fin,map_sub,map_add,map_mul,map_natCast] at F
  have M := planar_mismatch
  rw [map_sub] at M ⊢
  linear_combination F-2*M

end AdS5CFT4.Perturbative.BMN.RankTwo
#print axioms AdS5CFT4.Perturbative.BMN.RankTwo.same_operators
#print axioms AdS5CFT4.Perturbative.BMN.RankTwo.planar_mismatch
#print axioms AdS5CFT4.Perturbative.BMN.RankTwo.nonplanar_repair
