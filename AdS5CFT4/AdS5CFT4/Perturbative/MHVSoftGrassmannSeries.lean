import AdS5CFT4.Perturbative.MHVSoftDenominator

/-! Exact finite Grassmann polynomial in the holomorphic
soft parameter, in the original single exterior
algebra. Each true Q-factor has a hard part and a soft
part linear in ε. Actual multilinearity and the
finite subsets of the eight Q slots give explicit
powers and coefficients, including the one-slot
subleading insertion rather than a scalar placeholder. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MHVSoft
open Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual
open scoped Classical
variable {n:ℕ}

def hardFactors(u:Fin n→Weyl)(s:Weyl):Fin 8→Ward.LegVector (n+1):=
  Ward.qFactors (softU u s 0)
def softFactors(s:Weyl):Fin 8→Ward.LegVector (n+1):=
  Ward.qFactors (appendLeg (fun _:Fin n=>0) s)

theorem actual_q_factor_split(u:Fin n→Weyl)(s:Weyl)(ε:ℂ):
    Ward.qFactors (softU u s ε)=
      (fun k=>ε • softFactors (n:=n) s k)+hardFactors u s:=by
  funext k p
  rcases p with ⟨i,a⟩
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [Ward.qFactors,Ward.qVector,hardFactors,softFactors,Pi.add_apply,Pi.smul_apply,
      append_soft,softU_last,softSpinor,smul_eq_mul]
    split_ifs <;>ring
  · simp only [Ward.qFactors,Ward.qVector,hardFactors,softFactors,Pi.add_apply,Pi.smul_apply,
      append_hard,softU_hard,Pi.zero_apply,smul_eq_mul]
    split_ifs <;>ring

def wedgeSlot (u:Fin n→Weyl)(s:Weyl)(S:Finset (Fin 8)):Ward.SuperPoly (n+1):=
  ExteriorAlgebra.ιMulti ℂ 8 (S.piecewise (softFactors s) (hardFactors u s))

theorem actual_soft_wedge_polynomial(u:Fin n→Weyl)(s:Weyl)(ε:ℂ):
    Ward.delta8 (softU u s ε)=∑S:Finset (Fin 8),ε^S.card • wedgeSlot u s S:=by
  unfold Ward.delta8
  rw [actual_q_factor_split]
  let F:MultilinearMap (RingHom.id ℂ) (fun _:Fin 8=>Ward.LegVector (n+1)) (Ward.SuperPoly (n+1)):=
    (ExteriorAlgebra.ιMulti ℂ 8).toMultilinearMap
  change F ((fun k=>ε • softFactors s k)+hardFactors u s)=_
  rw [F.map_add_univ]
  apply sum_congr rfl
  intro S _
  have E:S.piecewise (fun k=>ε • softFactors (n:=n) s k) (hardFactors u s)=
      fun k=>(if k∈S then ε else 1) • (S.piecewise (softFactors s) (hardFactors u s)) k:=by
    funext k
    by_cases H:k∈S <;>simp [Finset.piecewise,H]
  rw [E,F.map_smul_univ]
  simp only [RingHom.id_apply]
  rw [prod_ite_mem_eq,prod_const]
  rfl

def firstInsertion(u:Fin n→Weyl)(s:Weyl):Ward.SuperPoly (n+1):=
  ∑S:Finset (Fin 8),if S.card=1 then wedgeSlot u s S else 0

def higherInsertion(u:Fin n→Weyl)(s:Weyl)(ε:ℂ):Ward.SuperPoly (n+1):=
  ∑S:Finset (Fin 8),if 2≤S.card then ε^(S.card-2) • wedgeSlot u s S else 0

theorem soft_empty_slot(u:Fin n→Weyl)(s:Weyl):
    wedgeSlot u s ∅=Ward.delta8 (softU u s 0):=by
  unfold wedgeSlot hardFactors Ward.delta8
  congr 1

theorem actual_soft_two_coefficients(u:Fin n→Weyl)(s:Weyl)(ε:ℂ):
    Ward.delta8 (softU u s ε)=
      Ward.delta8 (softU u s 0)+ε • firstInsertion u s+ε^2 • higherInsertion u s ε:=by
  rw [actual_soft_wedge_polynomial]
  have H(S:Finset (Fin 8)):
      ε^S.card • wedgeSlot u s S=
      (if S=∅ then wedgeSlot u s S else 0)+
        ε • (if S.card=1 then wedgeSlot u s S else 0)+
        ε^2 • (if 2≤S.card then ε^(S.card-2) • wedgeSlot u s S else 0):=by
    by_cases Z:S=∅
    · subst S;simp
    · have P:0<S.card:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr Z)
      by_cases O:S.card=1
      · simp [Z,O]
      · rw [if_neg Z,if_neg O,if_pos (by omega:2≤S.card),smul_zero,add_zero,zero_add,smul_smul,
          ←pow_add,show 2+(S.card-2)=S.card by omega]
  simp_rw [H,sum_add_distrib,←Finset.smul_sum]
  rw [sum_ite_eq']
  simp only [mem_univ,if_true,soft_empty_slot]
  rfl

#print axioms actual_soft_wedge_polynomial
#print axioms actual_soft_two_coefficients
end AdS5CFT4.Perturbative.MHVSoft
