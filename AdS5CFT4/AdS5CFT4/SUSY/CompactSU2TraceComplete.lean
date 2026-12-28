import AdS5CFT4.SUSY.CompactSU2TraceSpectrum

/-! Reverse exact inclusion: each of the four original
physical radial H eigenfamilies is itself a literal
multi-trace word (the top Ψ³ seed has factor 1/3).
Combined with the arbitrary trace reduction this gives
the complete trace-sector eigenfamily spanning result. -/
noncomputable section
open BigOperators Matrix Set
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def wordTrace(w:List Bool):Op 2:=trace (CompactTrace.wordMat physicalSix w)

lemma actual_trace_ZZ:wordTrace [false,false]=R:=by
  change trace (CompactTrace.bosonMat physicalSix*(CompactTrace.bosonMat physicalSix*1))=R
  rw [mul_one,CompactTrace.actual_boson_square,←actual_q_radial]
  unfold trace CompactTrace.diagOp
  simp only [diag,Matrix.diagonal_apply_eq,Fin.sum_univ_two,two_smul]

lemma actual_trace_ZPsi:wordTrace [false,true]=U:=by
  change trace (CompactTrace.bosonMat physicalSix*(CompactTrace.fermionMat physicalSix*1))=U
  rw [mul_one,CompactTrace.actual_trace_u,actual_u_radial]

lemma actual_trace_ZPsiPsi:wordTrace [false,true,true] scalarVac=V 2:=by
  change (trace (CompactTrace.bosonMat physicalSix*(CompactTrace.fermionMat physicalSix*
    (CompactTrace.fermionMat physicalSix*1))):Op 2) scalarVac=V 2
  rw [mul_one,CompactTrace.actual_trace_v,actual_v_seed]

lemma actual_trace_Psi3:wordTrace [true,true,true] scalarVac=(3:ℂ) • seed:=by
  change (trace (CompactTrace.fermionMat physicalSix*(CompactTrace.fermionMat physicalSix*
    (CompactTrace.fermionMat physicalSix*1))):Op 2) scalarVac=(3:ℂ) • seed
  rw [mul_one,CompactTrace.actual_trace_w,CompactTrace.w_t]
  have E:(3:Op 2)*CompactTrace.tOp physicalSix=(3:ℂ) • CompactTrace.tOp physicalSix:=by
    apply LinearMap.ext
    intro x
    norm_num [LinearMap.smul_apply,Module.End.mul_apply]
    change (3:ℕ) • (CompactTrace.tOp physicalSix) x = (3:ℂ) • (CompactTrace.tOp physicalSix) x
    simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul ℂ 3 ((CompactTrace.tOp physicalSix) x)).symm
  rw [E,LinearMap.add_apply,LinearMap.smul_apply,actual_t_seed,smul_smul]
  module

lemma actual_trace_cons(w:List Bool)(ws:List (List Bool)):traceState (w::ws)=wordTrace w (traceState ws):=rfl

lemma actual_radial_trace_read(k:ℕ)(ws:List (List Bool)):
    traceState (List.replicate k [false,false]++ws)=(R^k) (traceState ws):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [List.replicate_succ,List.cons_append,actual_trace_cons,actual_trace_ZZ,ih,pow_succ']
    rfl

lemma true_family_trace_mem(s:Fin 4)(k:ℕ):physicalFamily s k∈traceSpan:=by
  fin_cases s
  · have H:traceState (List.replicate k [false,false]++[])=scalarTower k:=by
      rw [actual_radial_trace_read]
      rfl
    change scalarTower k∈traceSpan
    rw [←H]
    exact Submodule.subset_span ⟨_,rfl⟩
  · have H:traceState (List.replicate k [false,false]++[[false,true]])=oddProtected k:=by
      rw [actual_radial_trace_read,actual_trace_cons,actual_trace_ZPsi]
      rfl
    change oddProtected k∈traceSpan
    rw [←H]
    exact Submodule.subset_span ⟨_,rfl⟩
  · have H:traceState (List.replicate k [false,false]++[[false,true,true]])=partner k:=by
      rw [actual_radial_trace_read,actual_trace_cons]
      change (R^k) (wordTrace [false,true,true] scalarVac)=_
      rw [actual_trace_ZPsiPsi]
      rfl
    change partner k∈traceSpan
    rw [←H]
    exact Submodule.subset_span ⟨_,rfl⟩
  · have H:traceState (List.replicate k [false,false]++[[true,true,true]])=(3:ℂ) • tower k:=by
      rw [actual_radial_trace_read,actual_trace_cons]
      change (R^k) (wordTrace [true,true,true] scalarVac)=_
      rw [actual_trace_Psi3,map_smul]
      rfl
    have J:traceState (List.replicate k [false,false]++[[true,true,true]])∈traceSpan:=
      Submodule.subset_span ⟨_,rfl⟩
    rw [H] at J
    have E:=traceSpan.smul_mem (1/3:ℂ) J
    simpa [physicalFamily,smul_smul] using E

theorem actual_complete_traceSpectrum:traceSpan=eigenSpan:=by
  apply le_antisymm actual_traceSpan_le
  apply Submodule.span_le.mpr
  rintro _ ⟨s,k,rfl⟩
  exact true_family_trace_mem s k

#print axioms true_family_trace_mem
#print axioms actual_complete_traceSpectrum
end AdS5CFT4.SUSY.CompactMixed
