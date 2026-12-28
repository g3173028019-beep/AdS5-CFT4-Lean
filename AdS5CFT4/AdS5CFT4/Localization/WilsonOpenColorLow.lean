import AdS5CFT4.Localization.WilsonOpenColor
/-! Direct finite coloring certificates for the first nonplanar
Wilson open-word Wick colors. The binary color count determines the
number of free color loops injectively for any permutation. Small
certificates use kernel reduction on the literal finite sets, not
native_decide or fitted interpolation in rank. -/
open Finset
namespace AdS5CFT4.Localization.WilsonOpenPath
open WilsonOpenColor
def explicitExtend{L:ℕ}(p:Equiv.Perm (Fin L)):Equiv.Perm (Fin (L+1)) where
  toFun:=Fin.lastCases (Fin.last L) (fun i↦(p i).castSucc)
  invFun:=Fin.lastCases (Fin.last L) (fun i↦(p.symm i).castSucc)
  left_inv:=by
    intro i
    induction i using Fin.lastCases <;> simp
  right_inv:=by
    intro i
    induction i using Fin.lastCases <;> simp
theorem explicit_ext{L:ℕ}(p:Equiv.Perm (Fin L)):explicitExtend p=extendPerm p:=by
  ext i
  induction i using Fin.lastCases <;> simp [explicitExtend,extend_cast,extend_last]

def binaryCount{n:ℕ}(p:Equiv.Perm (Fin n)):ℕ:=
  ∑u:Fin n→Fin 2,if ∀i:Fin n,u (p i)=u i then 1 else 0
lemma binary_eq{n:ℕ}(p:Equiv.Perm (Fin n)):binaryCount p=2^(cycles p):=by
  classical
  rw [←coloring_count]
  unfold binaryCount
  apply sum_congr rfl
  intro u _
  by_cases H:∀i:Fin n,u (p i)=u i <;> simp only [consistent, H, ite_true, ite_false]
lemma cycles_of_binary{n c:ℕ}(p:Equiv.Perm (Fin n))(h:binaryCount p=2^c):
    cycles p=c:=by
  apply Nat.pow_right_injective (a:=2) (by decide)
  change 2^(cycles p)=2^c
  rw [←binary_eq,h]

def tablePerm(a:Fin 3)(b:Fin 2):Equiv.Perm (Fin 3):=
  Equiv.Perm.decomposeFin.symm (a,Equiv.swap 0 b)
def loop3(a:Fin 3)(b:Fin 2):Equiv.Perm (Fin 4):=
  let p:=explicitExtend (tablePerm a b)
  p⁻¹*finRotate 4*p*(finRotate 4)⁻¹
theorem binary3(a:Fin 3)(b:Fin 2):
    binaryCount (loop3 a b)=2^(if a=0 ∧ b=0 then 4 else 2):=by
  fin_cases a <;> fin_cases b <;> decide +kernel
lemma cycle3(a:Fin 3)(b:Fin 2):
    cycles (loopPerm (finRotate 4) (finRotate 4) (extendPerm (tablePerm a b)))=
      if a=0 ∧ b=0 then 4 else 2:=by
  rw [←explicit_ext]
  apply cycles_of_binary
  exact binary3 a b
def permTwoEquiv:Equiv.Perm (Fin 2) ≃ Fin 2:=
  Equiv.Perm.decomposeFin.trans (Equiv.prodUnique _ _)
lemma permTwo_inverse(b:Fin 2):permTwoEquiv.symm b=Equiv.swap 0 b:=by
  change Equiv.Perm.decomposeFin.symm ((Equiv.prodUnique (Fin 2) (Equiv.Perm (Fin 1))).symm b) = _
  have H : (Equiv.prodUnique (Fin 2) (Equiv.Perm (Fin 1))).symm b = (b,1):=by
    apply Prod.ext
    · rfl
    · exact Subsingleton.elim _ _
  rw [H,Equiv.Perm.decomposeFin_symm_of_one]
noncomputable section
open MeasureTheory AdS5CFT4.Protected Gaussian
theorem measured_L3(N:ℕ):
    ∫z,openTrace 2 z ∂ensemble (Fin N×Fin N)=(N:ℂ)^4+5*(N:ℂ)^2:=by
  rw [all_length_color]
  let E:Equiv.Perm (Fin 3) ≃ Fin 3 × Fin 2 :=
    Equiv.Perm.decomposeFin.trans (Equiv.prodCongr (Equiv.refl _) permTwoEquiv)
  rw [←E.symm.sum_comp]
  rw [Fintype.sum_prod_type]
  have H(a:Fin 3)(b:Fin 2):E.symm (a,b)=tablePerm a b:=by
    change Equiv.Perm.decomposeFin.symm (a,permTwoEquiv.symm b)=_
    rw [permTwo_inverse]
    rfl
  change (∑a:Fin 3,∑b:Fin 2,(N:ℂ)^(cycles (loopPerm (finRotate 4) (finRotate 4) (extendPerm (E.symm (a,b))))))=_
  simp_rw [H,cycle3]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_two]
  norm_num
  ring
#print axioms measured_L3
end
end AdS5CFT4.Localization.WilsonOpenPath
