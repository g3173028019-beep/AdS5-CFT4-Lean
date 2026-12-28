import AdS5CFT4.Perturbative.TwistorSixRegular
/-! # Actual six-point tree R-invariant spurious-pole numerator.
The standard planar six-point NMHV tree ratio is the sum over three
even omitted labels (the physical tree normalization is external
input). For a shared omitted-pair cofactor Cᵢⱼ=0, the actual Gale
decomposition forces the corresponding two cofactor rows proportional.
The four surviving determinant factors and the genuine Grassmann
degree-four exterior numerator scale identically. Thus the signed
two reduced pole coefficients coincide exactly on the actual divisor,
and their simple-pole contributions cancel. This is not inferred
from a formal rational ansatz with unrelated denominators. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Finset
theorem actual_gale_plucker (z:Six) (P:(pivot z).det≠0) (i j k l:Fin 6):
    gale z i j*gale z k l-gale z i k*gale z j l+gale z i l*gale z j k=0:=by
  have C:gale z 4 5≠0:=by rw [gale_pivot];exact P
  rw [actual_gale_decomposition z P i j,actual_gale_decomposition z P k l,
      actual_gale_decomposition z P i k,actual_gale_decomposition z P j l,
      actual_gale_decomposition z P i l,actual_gale_decomposition z P j k]
  field_simp [C]
  ring
theorem actual_pole_rows (z:Six) (P:(pivot z).det≠0) (i j k:Fin 6)
    (Z:gale z i j=0) (K:gale z i k≠0) (l:Fin 6):
    gale z j l=(gale z j k/gale z i k)*gale z i l:=by
  have H:=actual_gale_plucker z P i j k l
  rw [Z,zero_mul,zero_sub] at H
  field_simp [K]
  have E:=eq_neg_of_add_eq_zero_right H
  rw [neg_neg] at E
  simpa [mul_comm] using E.symm
def reducedDenom (z:Six) (i j:Fin 6):ℂ:=∏l∈(univ.erase i).erase j,gale z i l
theorem reduced_card {i j:Fin 6} (I:i≠j):((univ.erase i).erase j).card=4:=by
  rw [card_erase_of_mem (mem_erase.mpr ⟨I.symm,mem_univ _⟩)]
  simp
theorem actual_reduced_denom (z:Six) (P:(pivot z).det≠0) (i j k:Fin 6)
    (I:i≠j) (Z:gale z i j=0) (K:gale z i k≠0):
    reducedDenom z j i=(gale z j k/gale z i k)^4*reducedDenom z i j:=by
  unfold reducedDenom
  have E:((univ.erase j).erase i:Finset (Fin 6))=(univ.erase i).erase j:=by
    ext l
    simp [and_comm]
  rw [E]
  calc
    _=∏l∈(univ.erase i).erase j,(gale z j k/gale z i k)*gale z i l:=by
      apply prod_congr rfl
      intro l _
      exact actual_pole_rows z P i j k Z K l
    _=_:=by rw [prod_mul_distrib,prod_const,reduced_card I]
theorem actual_reduced_nz (z:Six) (i j:Fin 6)
    (R:∀l:Fin 6,l≠i→l≠j→gale z i l≠0):reducedDenom z i j≠0:=by
  unfold reducedDenom
  apply prod_ne_zero_iff.mpr
  intro l L
  exact R l (mem_erase.mp (mem_erase.mp L).2).1 (mem_erase.mp L).1
theorem actual_rowDenom_factor (z:Six) (i j:Fin 6) (I:i≠j):
    rowDenom z i=gale z i j*reducedDenom z i j:=by
  unfold rowDenom reducedDenom
  exact (mul_prod_erase (univ.erase i) (gale z i) (mem_erase.mpr ⟨I.symm,mem_univ _⟩)).symm
section Odd
variable {V:Type*}[AddCommGroup V][Module ℂ V]
def rowDelta (z:Six) (χ:Fin 6→Fin 4→V) (i:Fin 6):ExteriorAlgebra ℂ V:=
  ExteriorAlgebra.ιMulti ℂ 4 (rowQ z χ i)
def reducedPole (z:Six) (χ:Fin 6→Fin 4→V) (i j:Fin 6):ExteriorAlgebra ℂ V:=
  (reducedDenom z i j)⁻¹•rowDelta z χ i
theorem actual_pole_Q (z:Six) (P:(pivot z).det≠0) (i j k:Fin 6)
    (Z:gale z i j=0) (K:gale z i k≠0) (χ:Fin 6→Fin 4→V):
    rowQ z χ j=(fun a=>(gale z j k/gale z i k)•rowQ z χ i a):=by
  funext a
  unfold rowQ
  rw [smul_sum]
  apply sum_congr rfl
  intro l _
  rw [actual_pole_rows z P i j k Z K l,smul_smul]
theorem actual_pole_delta (z:Six) (P:(pivot z).det≠0) (i j k:Fin 6)
    (Z:gale z i j=0) (K:gale z i k≠0) (χ:Fin 6→Fin 4→V):
    rowDelta z χ j=(gale z j k/gale z i k)^4•rowDelta z χ i:=by
  unfold rowDelta
  rw [actual_pole_Q z P i j k Z K χ]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (ExteriorAlgebra.ιMulti ℂ 4 (M:=V)).map_smul_univ
      (fun _=>gale z j k/gale z i k) (rowQ z χ i)
theorem actual_pole_residue_equal (z:Six) (P:(pivot z).det≠0) (i j k:Fin 6)
    (I:i≠j) (Z:gale z i j=0) (K:gale z i k≠0) (L:gale z j k≠0)
    (R:∀l:Fin 6,l≠i→l≠j→gale z i l≠0) (χ:Fin 6→Fin 4→V):
    reducedPole z χ j i=reducedPole z χ i j:=by
  unfold reducedPole
  rw [actual_reduced_denom z P i j k I Z K,actual_pole_delta z P i j k Z K χ,smul_smul]
  have E:((gale z j k/gale z i k)^4*reducedDenom z i j)⁻¹*(gale z j k/gale z i k)^4=
      (reducedDenom z i j)⁻¹:=by
    rw [mul_inv]
    field_simp [K,L,actual_reduced_nz z i j R]
  rw [E]
theorem actual_pole_remove (z:Six) (χ:Fin 6→Fin 4→V) (i j:Fin 6)
    (I:i≠j) (N:gale z i j≠0):
    gale z i j•rowBracket z χ i=reducedPole z χ i j:=by
  unfold rowBracket reducedPole rowDelta
  rw [actual_rowDenom_factor z i j I,smul_smul]
  have E:gale z i j*(gale z i j*reducedDenom z i j)⁻¹=(reducedDenom z i j)⁻¹:=by
    rw [mul_inv,←mul_assoc,mul_inv_cancel₀ N,one_mul]
  rw [E]
theorem actual_two_poles (z:Six) (χ:Fin 6→Fin 4→V) (i j:Fin 6)
    (I:i≠j) (N:gale z i j≠0):
    gale z i j•(rowBracket z χ i+rowBracket z χ j)=
      reducedPole z χ i j-reducedPole z χ j i:=by
  rw [smul_add,actual_pole_remove z χ i j I N]
  have M:gale z j i≠0:=by rw [gale_skew z j i];exact neg_ne_zero.mpr N
  rw [gale_skew z i j,neg_smul,actual_pole_remove z χ j i I.symm M,sub_eq_add_neg]
def treeSix (z:Six) (χ:Fin 6→Fin 4→V):ExteriorAlgebra ℂ V:=
  rowBracket z χ 0+rowBracket z χ 2+rowBracket z χ 4
def treePole02Cleared (z:Six) (χ:Fin 6→Fin 4→V):ExteriorAlgebra ℂ V:=
  reducedPole z χ 0 2-reducedPole z χ 2 0+gale z 0 2•rowBracket z χ 4
theorem actual_treePole02_clear (z:Six) (χ:Fin 6→Fin 4→V) (N:gale z 0 2≠0):
    gale z 0 2•treeSix z χ=treePole02Cleared z χ:=by
  unfold treeSix treePole02Cleared
  rw [smul_add,actual_two_poles z χ 0 2 (by decide) N]
theorem actual_treePole02_divisor (z:Six) (P:(pivot z).det≠0) (Z:gale z 0 2=0)
    (K:gale z 0 1≠0) (L:gale z 2 1≠0)
    (R:∀l:Fin 6,l≠0→l≠2→gale z 0 l≠0) (χ:Fin 6→Fin 4→V):
    treePole02Cleared z χ=0:=by
  unfold treePole02Cleared
  rw [actual_pole_residue_equal z P 0 2 1 (by decide) Z K L R χ,
    sub_self,Z,zero_smul,add_zero]
end Odd
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.actual_pole_residue_equal
#print axioms AdS5CFT4.Perturbative.Twistor.actual_treePole02_divisor
