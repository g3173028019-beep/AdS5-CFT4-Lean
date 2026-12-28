import AdS5CFT4.SUSY.CompactMixedTraceRing
import AdS5CFT4.SUSY.CompactSU2TraceSeeds
import AdS5CFT4.SUSY.CompactSU2ProtectedPhysical

/-! Complete selected compact SU(1|1) rank-two literal
trace sector at one loop. The original projected
creation words span exactly the four physical
nonzero radial eigenfamilies. -/
noncomputable section
open BigOperators Matrix Set
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def physicalFamily(s:Fin 4)(k:ℕ):Mix 2:=
  ![scalarTower k,oddProtected k,partner k,tower k] s
def energy(s:Fin 4)(k:ℕ):ℂ:=if s.val<2 then 0 else 6+4*(k:ℂ)
def familyRange:Set (Mix 2):={v|∃s k,v=physicalFamily s k}
def eigenSpan:Submodule ℂ (Mix 2):=Submodule.span ℂ familyRange

lemma family_mem(s:Fin 4)(k:ℕ):physicalFamily s k∈eigenSpan:=
  Submodule.subset_span ⟨s,k,rfl⟩

theorem actual_family_eigen(s:Fin 4)(k:ℕ):
    H 2 (physicalFamily s k)=energy s k • physicalFamily s k:=by
  fin_cases s <;>norm_num [physicalFamily,energy,actual_scalar_protected,actual_odd_protected,
    actual_radial_partner,actual_radial_tower]

theorem actual_family_nonzero(s:Fin 4)(k:ℕ):physicalFamily s k≠0:=by
  fin_cases s
  · exact actual_scalarTower_nonzero k
  · exact actual_oddProtected_nonzero k
  · exact radial_partner_nonzero k
  · exact radial_tower_nonzero k

lemma R_family(s:Fin 4)(k:ℕ):R (physicalFamily s k)=physicalFamily s (k+1):=by
  fin_cases s <;>simp [physicalFamily,←scalarTower_succ,←oddProtected_succ,←partner_succ,←tower_succ]

lemma R_eigenSpan{v:Mix 2}(V:v∈eigenSpan):R v∈eigenSpan:=by
  induction V using Submodule.span_induction with
  | mem x hx=>rcases hx with ⟨s,k,rfl⟩;rw [R_family];exact family_mem s _
  | zero=>simp
  | add x y hx hy ih jh=>rw [map_add];exact eigenSpan.add_mem ih jh
  | smul c x hx ih=>rw [map_smul];exact eigenSpan.smul_mem c ih

lemma qOp_half_R:CompactTrace.qOp physicalSix=(1/2:ℂ) • R:=by
  rw [←actual_q_radial,smul_smul]
  norm_num

theorem actual_traceNormal_mem{a:Op 2}(h:CompactTrace.TraceNormal physicalSix a):
    a scalarVac∈eigenSpan:=by
  induction h with
  | one=>exact family_mem 0 0
  | u=>rw [actual_u_radial];exact family_mem 1 0
  | v=>rw [actual_v_seed];exact family_mem 2 0
  | t=>rw [actual_t_seed];exact eigenSpan.smul_mem _ (family_mem 3 0)
  | zero=>simp
  | add h k ih ik=>rw [LinearMap.add_apply];exact eigenSpan.add_mem ih ik
  | neg h ih=>rw [LinearMap.neg_apply];exact eigenSpan.neg_mem ih
  | radial h ih=>
    rw [qOp_half_R]
    simp only [Module.End.mul_apply,LinearMap.smul_apply]
    exact eigenSpan.smul_mem _ (R_eigenSpan ih)

def traceState(ws:List (List Bool)):Mix 2:=CompactTrace.multiTrace physicalSix ws scalarVac
def traceSpan:Submodule ℂ (Mix 2):=Submodule.span ℂ (Set.range traceState)

theorem actual_all_trace_in_eigenSpan(ws:List (List Bool)):traceState ws∈eigenSpan:=
  actual_traceNormal_mem (CompactTrace.actual_multitrace_normal physicalSix ws)

theorem actual_traceSpan_le:traceSpan≤eigenSpan:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact actual_all_trace_in_eigenSpan w

#print axioms actual_family_eigen
#print axioms actual_family_nonzero
#print axioms actual_all_trace_in_eigenSpan
#print axioms actual_traceSpan_le
end AdS5CFT4.SUSY.CompactMixed
