import AdS5CFT4.Protected.FiniteColorPlanarCoeffBounds
import AdS5CFT4.Protected.FiniteColorPlanarScalarMeasure
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open AdS5CFT4.Protected.MultiFlavorJM (scalarFockPacket)
open scoped Classical BigOperators
variable {K N m:ℕ}
theorem actual_selected_count_read(adj rev flip:Bool)(a:Fin (m+2)→Label K 0)(p:PN (m+2)):
 (∑q:PN (m+2),(scalarSelectedCount adj rev flip q p:ℂ) • permTrace (N:=N) a q)=∑e:ScalarMark m,if scalarRouteSelect adj p rev e then permTrace a (scalarMarkStep rev flip p e) else 0:=by
 simp only [scalarSelectedCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_smul]
 rw [sum_comm];apply sum_congr rfl;intro e _
 by_cases H:scalarRouteSelect adj p rev e
 · simp only [H,true_and,if_true]
   rw [sum_eq_single (scalarMarkStep rev flip p e)]
   · simp
   · intro q _ h;simp [Ne.symm h]
   · simp
 · simp [H]
def scalarMarkedRead(adj:Bool)(a:Fin (m+2)→Label K 0)(p:PN (m+2))(rev:Bool)(e:ScalarMark m):Mix K 0 N:=
 if scalarRouteSelect adj p rev e then permTrace a (scalarMarkStep rev false p e)-permTrace a (scalarMarkStep rev true p e) else 0
theorem actual_scalar_coeff_read(adj:Bool)(a:Fin (m+2)→Label K 0)(p:PN (m+2)):
 (∑q:PN (m+2),scalarMarkedCoeff adj q p • permTrace (N:=N) a q)=(∑e:ScalarMark m,scalarMarkedRead adj a p false e)+(∑e:ScalarMark m,scalarMarkedRead adj a p true e):=by
 unfold scalarMarkedCoeff
 simp_rw [add_smul,sub_smul,sum_add_distrib,sum_sub_distrib,actual_selected_count_read]
 have E(rev:Bool):((∑e:ScalarMark m,if scalarRouteSelect adj p rev e then permTrace (N:=N) a (scalarMarkStep rev false p e) else 0)-(∑e:ScalarMark m,if scalarRouteSelect adj p rev e then permTrace a (scalarMarkStep rev true p e) else 0))=∑e:ScalarMark m,scalarMarkedRead adj a p rev e:=by
   rw [←sum_sub_distrib];apply sum_congr rfl;intro e _
   by_cases H:scalarRouteSelect adj p rev e <;> simp [scalarMarkedRead,H]
 rw [E,E]
lemma actual_weighted_split(a:Fin (m+2)→Label K 0)(p:PN (m+2))(r s:Fin (m+2)):
 scalarWeightedJoin (N:=N) a p r s=(N:ℂ) • (if r=p s then scalarJoinRead a p r s else 0)+(if r≠p s then scalarJoinRead a p r s else 0):=by
 unfold scalarWeightedJoin
 by_cases h:r=p s
 · simp only [if_pos h,if_neg (not_not_intro h),add_zero,Nat.cast_smul_eq_nsmul]
 · simp only [if_neg h,if_pos h,smul_zero,zero_add]
lemma actual_weighted_mark_split(a:Fin (m+2)→Label K 0)(p:PN (m+2))(rev:Bool)(e:ScalarMark m):
 (if rev then scalarWeightedJoin (N:=N) a p (secondSlot e.1 e.2) e.1 else scalarWeightedJoin a p e.1 (secondSlot e.1 e.2))=(N:ℂ) • scalarMarkedRead true a p rev e+scalarMarkedRead false a p rev e:=by
 rcases e with ⟨r,j⟩
 cases rev with
 |false=>simpa [scalarMarkedRead,scalarRouteSelect,scalarMarkStep,scalarMarkPair,scalarJoinRead,conjugatedJoin,graphSwap] using (actual_weighted_split (N:=N) a p r (secondSlot r j))
 |true=>simpa [scalarMarkedRead,scalarRouteSelect,scalarMarkStep,scalarMarkPair,scalarJoinRead,conjugatedJoin,graphSwap] using (actual_weighted_split (N:=N) a p (secondSlot r j) r)
theorem actual_scalar_matrix_column(hN:0<N)(a:Fin (m+2)→Label K 0)(p:PN (m+2)):
 H (scalarPairDensity K) (permTrace (N:=N) a p)=(∑q:PN (m+2),scalarMarkedCoeff true q p • permTrace a q)+(N:ℂ)⁻¹ • ∑q:PN (m+2),scalarMarkedCoeff false q p • permTrace a q:=by
 have NZ:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have E:(∑r:Fin (m+2),∑j:Fin (m+1),(scalarWeightedJoin (N:=N) a p r (secondSlot r j)+scalarWeightedJoin a p (secondSlot r j) r))=∑e:ScalarMark m,(scalarWeightedJoin a p e.1 (secondSlot e.1 e.2)+scalarWeightedJoin a p (secondSlot e.1 e.2) e.1):=
   (Fintype.sum_prod_type (fun e:ScalarMark m=>(scalarWeightedJoin (N:=N) a p e.1 (secondSlot e.1 e.2)+scalarWeightedJoin a p (secondSlot e.1 e.2) e.1))).symm
 rw [actual_scalar_fixed_source hN,E,actual_scalar_coeff_read,actual_scalar_coeff_read]
 have W(e:ScalarMark m):scalarWeightedJoin (N:=N) a p e.1 (secondSlot e.1 e.2)+scalarWeightedJoin a p (secondSlot e.1 e.2) e.1=((N:ℂ) • scalarMarkedRead true a p false e+scalarMarkedRead false a p false e)+((N:ℂ) • scalarMarkedRead true a p true e+scalarMarkedRead false a p true e):=
   congrArg₂ (·+·) (actual_weighted_mark_split a p false e) (actual_weighted_mark_split a p true e)
 simp_rw [W,sum_add_distrib,←smul_sum,smul_add,smul_smul]
 simp only [inv_mul_cancel₀ NZ,one_smul];abel
def scalarCoeffAct(adj:Bool)(v:PN (m+2)→ℂ)(q:PN (m+2)):ℂ:=∑p:PN (m+2),scalarMarkedCoeff adj q p*v p
lemma actual_scalar_packet_read(adj:Bool)(a:Fin (m+2)→Label K 0)(v:PN (m+2)→ℂ):
 scalarFockPacket N a (scalarCoeffAct adj v)=∑p:PN (m+2),v p • (∑q:PN (m+2),scalarMarkedCoeff adj q p • permTrace a q):=by
 unfold scalarFockPacket scalarCoeffAct
 simp_rw [sum_smul]
 rw [sum_comm];apply sum_congr rfl;intro p _
 rw [smul_sum];apply sum_congr rfl;intro q _
 rw [smul_smul,mul_comm (v p)]
theorem actual_scalar_packet_H(hN:0<N)(a:Fin (m+2)→Label K 0)(v:PN (m+2)→ℂ):
 H (scalarPairDensity K) (scalarFockPacket N a v)=scalarFockPacket N a (scalarCoeffAct true v)+(N:ℂ)⁻¹ • scalarFockPacket N a (scalarCoeffAct false v):=by
 change H (scalarPairDensity K) (∑p:PN (m+2),v p • permTrace (N:=N) a p)=_
 rw [map_sum]
 simp_rw [map_smul,actual_scalar_matrix_column hN,smul_add,smul_smul]
 rw [sum_add_distrib]
 have E(p:PN (m+2)):(v p*(N:ℂ)⁻¹) • (∑q:PN (m+2),scalarMarkedCoeff false q p • permTrace (N:=N) a q)=(N:ℂ)⁻¹ • (v p • ∑q:PN (m+2),scalarMarkedCoeff false q p • permTrace a q):=by rw [smul_smul,mul_comm (v p)]
 simp_rw [E,←smul_sum]
 rw [←actual_scalar_packet_read,←actual_scalar_packet_read]
#print axioms actual_selected_count_read
#print axioms actual_scalar_matrix_column
#print axioms actual_scalar_packet_H
end AdS5CFT4.SUSY.FullMixed
