import AdS5CFT4.SUSY.PPWaveDynamicOscillatorAlgebra
import AdS5CFT4.SUSY.CompactMixedNumber
/-! Genuine all finite-color compact SU(1|1) flavor supercharge
pair; here all oscillator labels again mean original color entries.
Use the checked finite-index CCR/CAR sums, not the earlier unverified
adjoint wrapper or any planar spectrum. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed

def flavorT(N:ℕ):Op N:=PPWaveDynamical.Tsel (Finset.univ:Finset (Color N))
def flavorLength(N:ℕ):Op N:=NB N+NF N

lemma S_selected(N:ℕ):S N=PPWaveDynamical.Ssel (Finset.univ:Finset (Color N)):=rfl
lemma flavorT_read(N:ℕ):flavorT N=∑p:Color N,FC p*BA p:=rfl

theorem actual_flavorST(N:ℕ):anti (S N) (flavorT N)=flavorLength N:=by
  rw [S_selected,flavorT,PPWaveDynamical.selST]
  unfold PPWaveDynamical.occSel PPWaveDynamical.occTerm flavorLength NB NF
  rw [Finset.sum_add_distrib]

theorem actual_flavorS_sq(N:ℕ):S N*S N=0:=by
  rw [S_selected]
  exact PPWaveDynamical.sSel_sq _
theorem actual_flavorT_sq(N:ℕ):flavorT N*flavorT N=0:=PPWaveDynamical.tSel_sq _

theorem actual_flavor_pair_adj(N:ℕ):Adj (S N) (flavorT N):=by
  rw [S_selected,flavorT]
  unfold PPWaveDynamical.Ssel PPWaveDynamical.Tsel
  apply Adj_sum
  intro i hi
  exact PPWaveDynamical.st_adj i

theorem flavorLength_S(N:ℕ):flavorLength N*S N=S N*flavorLength N:=by
  rw [←actual_flavorST,anti,add_mul,mul_add,mul_assoc,mul_assoc,actual_flavorS_sq,mul_zero,add_zero,
    ←mul_assoc (S N) (S N) (flavorT N),actual_flavorS_sq,zero_mul,zero_add]
theorem flavorLength_T(N:ℕ):flavorLength N*flavorT N=flavorT N*flavorLength N:=by
  rw [←actual_flavorST,anti,add_mul,mul_add,mul_assoc,mul_assoc,actual_flavorT_sq,mul_zero,zero_add,
    ←mul_assoc (flavorT N) (flavorT N) (S N),actual_flavorT_sq,zero_mul,add_zero]

#print axioms actual_flavorST
#print axioms actual_flavor_pair_adj
#print axioms flavorLength_S
#print axioms flavorLength_T
end AdS5CFT4.SUSY.CompactMixed
