import AdS5CFT4.Gauge.STUOpticalHoloUVRead
import AdS5CFT4.Gauge.STUOpticalAllResponse
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
open scoped BigOperators
variable {K V:Set ℂ}[CompactSpace K]
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

def optColOp(j:Fin 3)(a:CVec):End CVec:=({toFun:=fun x=>x j • a,map_add':=by intro x y;change (x j+y j) • a=_;exact add_smul _ _ _,map_smul':=by intro z x;change (z*x j) • a=z • (x j • a);rw [smul_smul]}:CVec→ₗ[ℂ]CVec).toContinuousLinearMap
def optColCLM(j:Fin 3):CVec→L[ℂ]End CVec:=({toFun:=optColOp j,map_add':=by intro a b;apply ContinuousLinearMap.ext;intro x;change x j • (a+b)=x j • a+x j • b;exact smul_add _ _ _,map_smul':=by intro z a;apply ContinuousLinearMap.ext;intro x;change x j • (z • a)=z • (x j • a);exact smul_comm _ _ _}:CVec→ₗ[ℂ]End CVec).toContinuousLinearMap

def holoReadOp(C:Fin 3→Holo K V OState)(P:OState→L[ℂ]CVec):Holo K V (End CVec):=
  ∑j:Fin 3,holoPostCLM ((optColCLM j).comp P) (C j)
theorem holo_read_op(C:Fin 3→Holo K V OState)(P:OState→L[ℂ]CVec)(q:K)(x:CVec):
    (holoReadOp C P).1 q x=∑j:Fin 3,x j • P ((C j).1 q):=by
  change evalCLM (V:=V) (E:=End CVec) q (∑j:Fin 3,holoPostCLM ((optColCLM j).comp P) (C j)) x=_
  rw [map_sum]
  change (ContinuousLinearMap.apply ℂ CVec x) (∑j:Fin 3,evalCLM (V:=V) (E:=End CVec) q (holoPostCLM ((optColCLM j).comp P) (C j)))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_at,holo_post_read];rfl

theorem actual_holo_optical_response(VK:V⊆K)(hV:IsOpen V)(Pos:∀q:K,0<(q:ℂ).re){Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    ∃R:Holo K V (End CVec),∀q:K,∀j:CVec,∃c:CVec,∃U:Ingoing Q h (q:ℂ) c,∃D:OpticalUVData (allCanonical U hp qp temp),
      D.src=j∧D.resp=(R.1 q) j:=by
  classical
  let G (i:Fin 3):HoloIngoing VK Q h (optUnit i):=(actual_holo_global_ingoing VK hV Pos hp qp temp (optUnit i)).some
  let C (i:Fin 3):Holo K V OState:=(actual_holo_uv_data hV (G i) hp qp temp).choose
  let U (q:K) (i:Fin 3):Ingoing Q h (q:ℂ) (optUnit i):=holo_ingoing_at (G i) q
  have P (q:K) (i:Fin 3):∃D:OpticalUVData (allCanonical (U q i) hp qp temp),D.src=((C i).1 q).1∧D.resp=((C i).1 q).2:=
    (actual_holo_uv_data hV (G i) hp qp temp).choose_spec q
  choose D HD using P
  have DS (q:K) (i:Fin 3):(D q i).src=((C i).1 q).1:=(HD q i).1
  have DB (q:K) (i:Fin 3):(D q i).resp=((C i).1 q).2:=(HD q i).2
  let S:=holoReadOp C (ContinuousLinearMap.fst ℂ CVec CVec)
  let B:=holoReadOp C (ContinuousLinearMap.snd ℂ CVec CVec)
  have SS (q:K)(x:CVec):S.1 q x=(optComboUV (U q) x hp qp temp (D q)).src:=by
    unfold S;rw [holo_read_op]
    funext i
    rw [Finset.sum_apply]
    change (∑j:Fin 3,x j*((C j).1 q).1 i)=∑j:Fin 3,x j*(D q j).src i
    apply Finset.sum_congr rfl
    intro j _;rw [DS]
  have BB (q:K)(x:CVec):B.1 q x=(optComboUV (U q) x hp qp temp (D q)).resp:=by
    unfold B;rw [holo_read_op]
    funext i
    rw [Finset.sum_apply]
    change (∑j:Fin 3,x j*((C j).1 q).2 i)=∑j:Fin 3,x j*(D q j).resp i
    apply Finset.sum_congr rfl
    intro j _;rw [DB]
  have SU (q:K):IsUnit (S.1 q):=by
    apply end_unit_of_injective
    intro x y H
    apply sub_eq_zero.mp
    apply opt_combo_sourcefree_zero (U q) (x-y) hp qp temp (Pos q) (D q)
    have Z:S.1 q (x-y)=0:=by rw [map_sub,H,sub_self]
    exact (SS q (x-y)).symm.trans Z
  let SI:=holoInverse VK hV S SU
  let R:=holoOp (holoPostCLM (ContinuousLinearMap.compL ℂ CVec CVec CVec) B) SI
  refine ⟨R,?_⟩
  intro q j
  let a:=(SI.1 q) j
  let M:=optCombo (U q) a
  let E:=optComboUV (U q) a hp qp temp (D q)
  have H:S.1 q a=j:=by
    change S.1 q (Ring.inverse (S.1 q) j)=j
    exact congrArg (fun T:End CVec=>T j) (Ring.mul_inverse_cancel _ (SU q))
  have RR:R.1 q=(B.1 q).comp (SI.1 q):=by
    change (holoOp (holoPostCLM (ContinuousLinearMap.compL ℂ CVec CVec CVec) B) SI).1 q=_
    rw [holo_op_read,holo_post_read];rfl
  have BB0:E.resp=R.1 q j:=(BB q a).symm.trans (congrArg (fun T:End CVec=>T j) RR.symm)
  exact ⟨a,M,E,(SS q a).symm.trans H,BB0⟩
#print axioms actual_holo_optical_response
end AdS5CFT4.Gauge.STUOpticalAll
