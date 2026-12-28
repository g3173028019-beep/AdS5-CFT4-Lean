import AdS5CFT4.Localization.WilsonOpenImpurityGram
import AdS5CFT4.Localization.WilsonOpenColorFour
/-! Exact one-impurity length four tree Gram. The finite matrices
that multiply N^3,N are independently certified by enumerating
literal marked permutations and their previously proved free
color cycle counts. The rank N is arbitrary, not interpolated. -/
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical
namespace AdS5CFT4.Localization.WilsonOpenPath
open WilsonOpenColor AdS5CFT4.Protected Gaussian

def coeff4 (k:ℕ)(r s:Fin 4):ℕ:=
  ∑a:Fin 4,∑b:Fin 3,∑d:Fin 2,
    if tablePerm4 a b d s=r ∧ exponent4 a b d=k then 1 else 0
def C3 : Matrix (Fin 4) (Fin 4) ℕ:=
  !![5,3,4,3;3,3,5,4;4,5,3,3;3,4,3,5]
def C1 : Matrix (Fin 4) (Fin 4) ℕ:=
  !![0,3,2,3;3,2,1,2;2,1,2,3;3,2,3,0]

set_option maxHeartbeats 1000000 in
theorem count3(r s:Fin 4):coeff4 3 r s=C3 r s:=by
  fin_cases r <;> fin_cases s <;> decide +kernel
set_option maxHeartbeats 1000000 in
theorem count1(r s:Fin 4):coeff4 1 r s=C1 r s:=by
  fin_cases r <;> fin_cases s <;> decide +kernel
set_option maxHeartbeats 1000000 in
theorem count5(r s:Fin 4):coeff4 5 r s=if r=s then 1 else 0:=by
  fin_cases r <;> fin_cases s <;> decide +kernel

lemma power_split(N:ℕ)(r s a:Fin 4)(b:Fin 3)(d:Fin 2):
    (if tablePerm4 a b d s=r then (N:ℂ)^(exponent4 a b d) else 0)=
      (if tablePerm4 a b d s=r ∧ exponent4 a b d=5 then (1:ℂ) else 0)*(N:ℂ)^5+
      (if tablePerm4 a b d s=r ∧ exponent4 a b d=3 then (1:ℂ) else 0)*(N:ℂ)^3+
      (if tablePerm4 a b d s=r ∧ exponent4 a b d=1 then (1:ℂ) else 0)*(N:ℂ):=by
  by_cases H:tablePerm4 a b d s=r
  · simp only [H,if_pos,true_and]
    have E:exponent4 a b d=5 ∨ exponent4 a b d=3 ∨ exponent4 a b d=1:=by
      unfold exponent4
      split_ifs <;> simp
    rcases E with E|E|E <;> norm_num [E]
  · simp [H]

def gram4(N:ℕ)(r s:Fin 4):ℂ:=
    (if r=s then (N:ℂ)^5 else 0)+(C3 r s:ℂ)*(N:ℂ)^3+(C1 r s:ℂ)*(N:ℂ)

theorem measured_gram4(N:ℕ)(r s:Fin 4):
    ∫z,markGram (N:=N) r s z ∂ensemble (Bool×(Fin N×Fin N))=gram4 N r s:=by
  rw [actual_marked_color]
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
  change (∑a:Fin 4,∑b:Fin 3,∑d:Fin 2,if E.symm (a,(b,d)) s=r then
      (N:ℂ)^(cycles (loopPerm (finRotate 5) (finRotate 5) (extendPerm (E.symm (a,(b,d)))))) else 0)=_
  simp only [H,cycle4,power_split,sum_add_distrib,←sum_mul]
  have B(k:ℕ):(∑a:Fin 4,∑b:Fin 3,∑d:Fin 2,
      if tablePerm4 a b d s=r ∧ exponent4 a b d=k then (1:ℂ) else 0)=(coeff4 k r s:ℂ):=by
    unfold coeff4
    push_cast
    rfl
  rw [B 5,B 3,B 1]
  rw [count5,count3,count1]
  unfold gram4
  by_cases R:r=s <;> simp [R]

#print axioms measured_gram4
end AdS5CFT4.Localization.WilsonOpenPath
