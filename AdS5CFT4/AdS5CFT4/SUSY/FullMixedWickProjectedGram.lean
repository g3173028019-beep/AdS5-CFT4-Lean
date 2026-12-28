import AdS5CFT4.SUSY.FullMixedWickProjectedOps
import AdS5CFT4.SUSY.FullMixedSUPermAction
import AdS5CFT4.SUSY.FullMixedPermTraceGauss

/-! Exact all-rank physical SU(N) graded trace Gram. The Wick
routes and all Koszul signs are the same literal contractions
as before, but every leg now uses the genuine traceless color
covariance. No replacement of SU by U or large-N approximation. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def suTuple {K L N n:ℕ}(p:Fin n→MMode K L N):Mix K L N:=
  suWordState (List.ofFn p)

lemma suTuple_succ {K L N n:ℕ}(p:Fin (n+1)→MMode K L N):
    suTuple p=suCreator (p 0).1 (p 0).2 (suTuple (p∘Fin.succ)):=by
  simp [suTuple,List.ofFn_succ,suWordState,Function.comp_def]

lemma su_erased_succ {K L N n:ℕ}(p:Fin (n+2)→MMode K L N)(i:Fin (n+1)):
    suTuple (p∘i.succ.succAbove)=
      suCreator (p 0).1 (p 0).2 (suTuple ((p∘Fin.succ)∘i.succAbove)):=by
  rw [suTuple_succ]
  congr 1 <;>simp [Function.comp_def]

lemma su_tuple_cut {K L N n:ℕ}(hN:0<N)(a:MMode K L N)(p:Fin (n+1)→MMode K L N):
    suRemove a (suTuple p)=
      ∑i:Fin (n+1), (prefixWeight a.1 (Prod.fst∘p) i*suDelta a (p i)) •
        suTuple (p∘i.succAbove) :=by
  induction n with
  | zero =>
    rw [suTuple_succ,Fin.sum_univ_one,prefix_zero,one_mul]
    change suRemove a (suCreator (p 0).1 (p 0).2 (vacuum K L N))=
      suDelta a (p 0) • vacuum K L N
    rw [actual_projectedCAR hN,projected_remove_vac,map_zero,smul_zero,add_zero]
  | succ n IH =>
    conv_rhs=>rw [Fin.sum_univ_succ,prefix_zero,one_mul,Fin.succAbove_zero]
    rw [suTuple_succ,actual_projectedCAR hN,IH (p∘Fin.succ)]
    simp only [map_sum,smul_sum,map_smul,smul_smul,prefix_succ,Function.comp_apply,
      ←Function.comp_assoc]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [su_erased_succ,mul_assoc]

theorem actual_SU_Wick_step {K L N n:ℕ}(hN:0<N)(a b:Fin (n+1)→MMode K L N):
    gram (suTuple a) (suTuple b)=
      ∑i:Fin (n+1), (prefixWeight (a 0).1 (Prod.fst∘b) i*suDelta (a 0) (b i))*
        gram (suTuple (a∘Fin.succ)) (suTuple (b∘i.succAbove)):=by
  rw [suTuple_succ a,su_mode_adjoint (a 0),su_tuple_cut hN]
  change gramRight (suTuple (a∘Fin.succ)) _=_
  rw [map_sum]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem actual_SU_Wick_perm {K L N:ℕ}(hN:0<N)(n:ℕ)(a b:Fin n→MMode K L N):
    gram (suTuple a) (suTuple b)=
      ∑p:Equiv.Perm (Fin n),routeWeight n (Prod.fst∘a) (Prod.fst∘b) p*
        ∏i:Fin n,suDelta (a i) (b (p i)) :=by
  induction n with
  | zero =>
    change gram (vacuum K L N) (vacuum K L N)=_
    rw [vacuum_norm]
    simp [routeWeight]
  | succ n IH =>
    rw [actual_SU_Wick_step hN,←Equiv.sum_comp (routeEquiv n)]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [IH,mul_sum]
    apply sum_congr rfl
    intro q _
    change _=routeWeight (n+1) (Prod.fst∘a) (Prod.fst∘b) (firstRoute i q)*
      ∏j:Fin (n+1),suDelta (a j) (b (firstRoute i q j))
    rw [routeWeight_step,Fin.prod_univ_succ]
    simp only [route_zero,route_succ,Function.comp_apply,←Function.comp_assoc]
    ring

/-- The literal trace sum of the already used physical
finite-color grade, not a new formal trace polynomial. -/
theorem actual_SU_trace_Gram {K L N m:ℕ}(hN:0<N)(a b:Fin (m+2)→Label K L)
    (s t:Equiv.Perm (Fin (m+2))):
    gram (suPermTrace (N:=N) a s) (suPermTrace b t)=
      ∑p:Equiv.Perm (Fin (m+2)),routeWeight (m+2) a b p*
        (∑u:Fin (m+2)→Fin N,∑v:Fin (m+2)→Fin N,
          ∏i:Fin (m+2),suDelta (colorWord a s u i) (colorWord b t v (p i))) :=by
  change gram (∑u:Fin (m+2)→Fin N,suTuple (colorWord a s u))
    (∑v:Fin (m+2)→Fin N,suTuple (colorWord b t v))=_
  rw [gram_sum_left]
  simp_rw [gram_sum_right,actual_SU_Wick_perm hN]
  change (∑u:Fin (m+2)→Fin N,∑v:Fin (m+2)→Fin N,
    ∑p:Equiv.Perm (Fin (m+2)),routeWeight (m+2) a b p*
      ∏i:Fin (m+2),suDelta (colorWord a s u i) (colorWord b t v (p i)))=_
  conv_lhs=>enter [2,u];rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p _
  simp_rw [←Finset.mul_sum]

#print axioms actual_SU_Wick_perm
#print axioms actual_SU_trace_Gram
end AdS5CFT4.SUSY.FullMixed
