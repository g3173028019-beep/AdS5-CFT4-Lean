import AdS5CFT4.Protected.IIBMassiveScalarWeights
noncomputable section
namespace AdS5CFT4.Protected.IIBMassiveCharacter
open Finset
def arr(k:Fin 3)(r s:ℤ):ℤ:=if k=0 then (if r=0∧s=0 then 1 else 0) else
 if k=1 then (if r=0∧s=0 then 2 else if r.natAbs≤1∧s.natAbs≤1 then 1 else 0) else
 if r=0∧s=0 then 4 else if r.natAbs+s.natAbs=1 then 2 else
 if (r.natAbs=1∧s.natAbs=1)∨(r.natAbs=2∧s=0)∨(r=0∧s.natAbs=2) then 1 else 0
lemma outside(k:Fin 3)(r s:ℤ)(H:2<r.natAbs∨2<s.natAbs):arr k r s=0:=by
 fin_cases k <;> unfold arr <;> split_ifs <;> first | rfl | omega
def arrRead(k:Fin 3)(x y:K):K:=∑ i:Fin 5,∑ j:Fin 5,(arr k ((i:ℤ)-2) ((j:ℤ)-2):K)*x^(2*((i:ℤ)-2))*y^(2*((j:ℤ)-2))
theorem actual_arr0(x y:K)(hx:x≠0)(hy:y≠0):arrRead 0 x y=1:=by
 norm_num [arrRead,arr,Fin.sum_univ_succ] <;>(try simp [zpow_natCast,zpow_neg]) <;>field_simp [hx,hy] <;>ring
theorem actual_arrA(x y:K)(hx:x≠0)(hy:y≠0):arrRead 1 x y=Achar (z x) (z y):=by
 norm_num [arrRead,arr,Fin.sum_univ_succ,Achar,z] <;>(try simp [zpow_natCast,zpow_neg]) <;>field_simp [hx,hy] <;>ring
theorem actual_arrB(x y:K)(hx:x≠0)(hy:y≠0):arrRead 2 x y=Bchar (z x) (z y):=by
 norm_num [arrRead,arr,Fin.sum_univ_succ,Bchar,z] <;>(try simp [zpow_natCast,zpow_neg]) <;>field_simp [hx,hy] <;>ring
theorem actual_den(u v:K)(hu:u≠0)(hv:v≠0):
 (1-u⁻¹*v)*(1-u⁻¹*v⁻¹)*(1-u⁻¹)*(1-v⁻¹)=1-v⁻¹-(u⁻¹)^3+(u⁻¹)^3*v⁻¹-u⁻¹*v+u⁻¹*(v⁻¹)^2+(u⁻¹)^2*v-(u⁻¹)^2*(v⁻¹)^2:=by
 field_simp [hu,hv]<;>ring

#print axioms actual_arr0
#print axioms actual_arrA
#print axioms actual_arrB
#print axioms actual_den
end AdS5CFT4.Protected.IIBMassiveCharacter
