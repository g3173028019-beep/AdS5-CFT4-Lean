import AdS5CFT4.Perturbative.XYBilocalOrder

/-! Actual finite open-chain bulk XXX Hamiltonian and
nonlocal bilocal charge. The measured local boundary
commutator telescopes exactly, leaving a genuine
endpoint term. This is the cut/open-chain bulk one-loop
SU(2) density, not a claim about extra defect endpoint
interactions or a finite periodic chain's Yangian
conservation. The local density is the very exchange
1-P of the previously verified planar color/D₂ chain. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XYBilocal
open Finset Equiv Equiv.Perm
open scoped BigOperators

def Hopen(m:ℕ):Op (m+1):=∑i:Fin m,(1-P i.castSucc i.succ)

theorem telescope_Z (m:ℕ):
    (∑i:Fin m,(Z i.castSucc-Z i.succ))=Z (0:Fin (m+1))-Z (Fin.last m):=by
  have E:(∑i:Fin m,Z i.castSucc)+Z (Fin.last m)=
      Z (0:Fin (m+1))+(∑i:Fin m,Z i.succ):=by
    have L:=Fin.sum_univ_castSucc (fun i:Fin (m+1)=>Z i)
    have R:=Fin.sum_univ_succ (fun i:Fin (m+1)=>Z i)
    exact L.symm.trans R
  rw [sum_sub_distrib]
  calc
    _=((∑i:Fin m,Z i.castSucc)+Z (Fin.last m))-
        ((∑i:Fin m,Z i.succ)+Z (Fin.last m)):=by abel
    _=_:=by rw [E];abel

theorem actual_open_Yangian_boundary(m:ℕ):
    Hopen m*Q (m+1)-Q (m+1)*Hopen m=
      Z (0:Fin (m+1))-Z (Fin.last m):=by
  unfold Hopen
  rw [sum_mul,mul_sum,←sum_sub_distrib]
  have E(i:Fin m): (1-P i.castSucc i.succ)*Q (m+1)-Q (m+1)*(1-P i.castSucc i.succ)=
      Z i.castSucc-Z i.succ:=local_boundary (by rfl)
  simp_rw [E]
  exact telescope_Z m

theorem scaled_open_boundary(m:ℕ)(g:ℂ):
    (g•Hopen m)*Q (m+1)-Q (m+1)*(g•Hopen m)=
      g•(Z (0:Fin (m+1))-Z (Fin.last m)):=by
  rw [smul_mul_assoc,mul_smul_comm]
  calc
    _=g•(Hopen m*Q (m+1)-Q (m+1)*Hopen m):=(smul_sub g _ _).symm
    _=_:=by rw [actual_open_Yangian_boundary]

/-- Even a globally cyclically invariant state need not
remain cyclic under the ordered nonlocal bilocal. This
selected actual three-site check exhibits the obstruction
to treating Q as a conserved finite cyclic gauge trace
charge without an additional argument. -/
def w0:Config 3:=![false,true,true]

theorem actual_cyclic_obstruction:
    Q 3 (fun _=>1) w0= -2 ∧
      Q 3 (fun _=>1) (w0∘finRotate 3)=2:=by
  have E:Q 3=B 0 1+B 0 2+B 1 2:=by
    unfold Q
    simp only [Fin.sum_univ_three]
    norm_num
  have W:w0∘finRotate 3=(![true,true,false]:Config 3):=by decide
  rw [E,W]
  constructor <;>
    simp only [LinearMap.add_apply,Pi.add_apply,actual_B_action,mag,w0] <;> norm_num

#print axioms actual_open_Yangian_boundary
#print axioms actual_cyclic_obstruction
end AdS5CFT4.Perturbative.XYBilocal
