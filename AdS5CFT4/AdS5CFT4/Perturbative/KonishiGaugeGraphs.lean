import AdS5CFT4.Perturbative.KonishiChiralPermutations
import AdS5CFT4.Perturbative.QuarticMixing

/-! # Independent four-dimensional planar four-loop readout

Input: the coefficients of the full subtracted-plus-wrapping gauge
supergraphs in Fiamberti et al., arXiv:0806.2095v2, (5.1).
No field-theory eigenvalue is inserted. The actual chiral operators
are evaluated on Tr(XZXZ)−Tr(XXZZ); the antisymmetric scheme combination
cancels; the fixed subtraction coefficient is determined by Appendix B. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Konishi.Chiral
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def graphAction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (z w β e d : ℂ) (χ : List ℕ→V) : V:=
  (200-16*z) • χ [1]-(150-24*z+40*w) • (χ [1,2]+χ [2,1])+
  (88+8*e+24*z-40*w) • χ [1,3]+(60-24*z+40*w) • (χ [1,2,3]+χ [3,2,1])-
  (4/3-2*β-4*e+d) • χ [1,3,2]-(20/3-2*β-4*e-d) • χ [2,1,3]+
  (4*(1-z)) • χ [2,4,1,3]-(10-8*z) • (χ [1,4,3,2]+χ [4,1,2,3])-
  (12+2*β+4*e) • χ [2,1,3,2]+(4-8*z) • χ [4,1,3,2]

theorem gauge_read (z w β e d : ℂ) :
    graphAction z w β e d (fun s=>delta s (trWord (ι:=ι) (R:=ℂ)))=
      (-2688+864*z-72*β-48*e-1440*w) • descendant:=by
  have E (s : List ℕ) (m : ℤ) (h : (s,m)∈table) :
      delta s (trWord (ι:=ι) (R:=ℂ))=(m:ℂ) • descendant:=by
    rw [measured s m h,Int.cast_smul_eq_zsmul]
  dsimp only [graphAction]
  rw [E [1] (-6) (by decide),
    E [1, 2] (6) (by decide),
    E [2, 1] (6) (by decide),
    E [1, 3] (12) (by decide),
    E [1, 2, 3] (-6) (by decide),
    E [3, 2, 1] (-6) (by decide),
    E [1, 3, 2] (-12) (by decide),
    E [2, 1, 3] (-12) (by decide),
    E [2, 4, 1, 3] (24) (by decide),
    E [1, 4, 3, 2] (6) (by decide),
    E [4, 1, 2, 3] (6) (by decide),
    E [2, 1, 3, 2] (12) (by decide),
    E [4, 1, 3, 2] (12) (by decide)]
  norm_num only [Int.cast_neg,Int.cast_ofNat]
  simp only [←add_smul,smul_smul,←sub_smul]
  congr 1;ring

/-- Two independent simple-pole residues (Appendix B) fix the subtraction
scheme and dressing coefficient, rather than silently setting ε₃ₐ=0. -/
theorem scheme (z β e : ℂ) (A : -2*(8+2*e)=0) (B : -12-2*β-4*e=4-8*z) :
    e= -4 ∧ β=4*z:=by
  constructor
  · linear_combination -(1/4)*A
  · linear_combination (1/2)*A-(1/2)*B

theorem field_result (z w d : ℂ) :
    graphAction z w (4*z) (-4) d (fun s=>delta s (trWord (ι:=ι) (R:=ℂ)))=
      (-2496+576*z-1440*w) • descendant:=by rw [gauge_read];congr 1;ring

/-- A traceless pair of genuine color matrix units evaluates the chosen
trace difference to one at every rank at least two. -/
theorem physical_descendant {i j : ι} (h : i≠j) :
    readAt (Matrix.single i j (1:ℂ)) (Matrix.single j i 1) (descendant (R:=ℂ))=1:=by
  have A:=(matrix_unit_witness (R:=ℂ) i j h).2.2
  change readAt _ _ (alternatingFour-blockFour)=_
  rw [map_sub] at A ⊢;linear_combination -A

end AdS5CFT4.Perturbative.Konishi.Chiral
#print axioms AdS5CFT4.Perturbative.Konishi.Chiral.gauge_read
#print axioms AdS5CFT4.Perturbative.Konishi.Chiral.physical_descendant
