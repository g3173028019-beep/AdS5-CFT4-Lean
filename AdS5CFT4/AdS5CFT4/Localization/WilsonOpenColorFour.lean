import AdS5CFT4.Localization.WilsonOpenColorLow
/-! The next length already contains two handles. Every coefficient
comes from an actual binary-color finite count, which determines the
free color-loop exponent for *all* rank N. The full 24-entry
certificate is checked by kernel reduction. -/
open Finset
namespace AdS5CFT4.Localization.WilsonOpenPath
open WilsonOpenColor
def tablePerm4(a:Fin 4)(b:Fin 3)(d:Fin 2):Equiv.Perm (Fin 4):=
  Equiv.Perm.decomposeFin.symm (a,tablePerm b d)
def loop4(a:Fin 4)(b:Fin 3)(d:Fin 2):Equiv.Perm (Fin 5):=
  let p:=explicitExtend (tablePerm4 a b d)
  p⁻¹*finRotate 5*p*(finRotate 5)⁻¹
def exponent4(a:Fin 4)(b:Fin 3)(d:Fin 2):ℕ:=
  if a=0 ∧ b=0 ∧ d=0 then 5
  else if (a=1 ∧ ((b=0 ∧ d=1) ∨ b=2)) ∨
    (a=2 ∧ b≠2 ∧ d=1) ∨ (a=3 ∧ ((b=0 ∧ d=1)∨(b≠0 ∧ d=0)))
  then 1 else 3
set_option maxHeartbeats 1000000 in
theorem binary4(a:Fin 4)(b:Fin 3)(d:Fin 2):
    binaryCount (loop4 a b d)=2^(exponent4 a b d):=by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> decide +kernel
lemma cycle4(a:Fin 4)(b:Fin 3)(d:Fin 2):
    cycles (loopPerm (finRotate 5) (finRotate 5) (extendPerm (tablePerm4 a b d)))=
      exponent4 a b d:=by
  rw [←explicit_ext]
  apply cycles_of_binary
  exact binary4 a b d
noncomputable section
open MeasureTheory AdS5CFT4.Protected Gaussian
theorem measured_L4(N:ℕ):
    ∫z,openTrace 3 z ∂ensemble (Fin N×Fin N)=(N:ℂ)^5+15*(N:ℂ)^3+8*(N:ℂ):=by
  rw [all_length_color]
  let E3:Equiv.Perm (Fin 3) ≃ Fin 3 × Fin 2 :=
    Equiv.Perm.decomposeFin.trans (Equiv.prodCongr (Equiv.refl _) permTwoEquiv)
  let E:Equiv.Perm (Fin 4) ≃ Fin 4 × (Fin 3 × Fin 2) :=
    Equiv.Perm.decomposeFin.trans (Equiv.prodCongr (Equiv.refl _) E3)
  rw [←E.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  have H(a:Fin 4)(b:Fin 3)(d:Fin 2):E.symm (a,(b,d))=tablePerm4 a b d:=by
    change Equiv.Perm.decomposeFin.symm (a,Equiv.Perm.decomposeFin.symm (b,permTwoEquiv.symm d))=_
    rw [permTwo_inverse]
    rfl
  change (∑a:Fin 4,∑b:Fin 3,∑d:Fin 2,(N:ℂ)^(cycles (loopPerm (finRotate 5) (finRotate 5) (extendPerm (E.symm (a,(b,d)))))))=_
  simp_rw [H,cycle4]
  simp only [Fin.sum_univ_four,Fin.sum_univ_three,Fin.sum_univ_two]
  norm_num [exponent4]
  ring
#print axioms measured_L4
end
end AdS5CFT4.Localization.WilsonOpenPath
