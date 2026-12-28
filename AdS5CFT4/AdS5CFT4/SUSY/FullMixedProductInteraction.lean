import AdS5CFT4.SUSY.FullMixedCreatorCrossing

/-! Exact non-derivation of the original finite-color H₂ on
products. The two internal terms are isolated from the actual
two crossed hits. All of them retain the original commutator
color sewing and true graded density. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def HleftCreator {K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(w:Word K L N):Op K L N:=
  ∑u:Packet K L N,∑v:Packet K L N,coefficient h u v •
    (pairCreate u*doubleCreatorCut (first v) (second v) w)

def crossHit {K L N:ℕ}(v:Packet K L N)(w:Word K L N)(W:Mix K L N):Mix K L N:=
  leftCrossCut (first v) (second v) w (remove (second v) W)+
  crossing (first v).1 w • creatorCut (second v) w (remove (first v) W)

def HcrossRead {K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(w:Word K L N)(W:Mix K L N):Mix K L N:=
  ∑u:Packet K L N,∑v:Packet K L N,coefficient h u v • pairCreate u (crossHit v w W)

lemma actual_internal_left {K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(w:Word K L N):
    HleftCreator h w (vacuum K L N)=H h (suWordState w):=by
  simp only [HleftCreator,H,LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,
    actual_left_vac,ordered,pairRemove]

lemma actual_vertex_product {K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(he:evenDensity h)
    (u v:Packet K L N)(w:Word K L N)(W:Mix K L N):
    coefficient h u v • ordered u v (suWordOp w W)=
      coefficient h u v • pairCreate u (doubleCreatorCut (first v) (second v) w W)+
      coefficient h u v • suWordOp w (ordered u v W)+
      coefficient h u v • pairCreate u (crossHit v w W):=by
  have A:=actual_double_creator_derivative (first v) (second v) w W
  change remove (second v) (remove (first v) (suWordOp w W))=_ at A
  rw [show ordered u v (suWordOp w W)=
    pairCreate u (remove (second v) (remove (first v) (suWordOp w W))) by rfl,A]
  rw [show (crossing (first v).1 w*crossing (second v).1 w) •
      suWordOp w (remove (second v) (remove (first v) W))=
    pairCross v w • suWordOp w (pairRemove v W) by rfl]
  simp only [map_add,smul_add,actual_right_spectator h he]
  unfold crossHit
  simp only [map_add,smul_add]
  abel

theorem actual_product_interaction {K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(he:evenDensity h)
    (w:Word K L N)(W:Mix K L N):
    H h (suWordOp w W)=HleftCreator h w W+suWordOp w (H h W)+HcrossRead h w W:=by
  unfold H HleftCreator HcrossRead
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,map_sum,map_smul,
    actual_vertex_product h he,sum_add_distrib]

/-- Ordered actual daughter trace product and the exact same
finite color one-loop source. The cross sum hits one leg in
each distinct daughter, with every grade sign retained. -/
theorem actual_trace_product_interaction {K L N m n:ℕ}(h:LPair K L→LPair K L→ℂ)(he:evenDensity h)
    (b:Fin m→Label K L)(t:TracePerm m)(c:Fin n→Label K L)(r:TracePerm n):
    H h (suTraceCreation (N:=N) b t (suTraceState c r))=
      (∑v:Colors N m,HleftCreator h (List.ofFn (colorWord b t v)) (suTraceState c r))+
      suTraceCreation b t (H h (suTraceState c r))+
      (∑v:Colors N m,HcrossRead h (List.ofFn (colorWord b t v)) (suTraceState c r)):=by
  unfold suTraceCreation
  simp only [LinearMap.sum_apply,map_sum,actual_product_interaction h he,sum_add_distrib]

#print axioms actual_vertex_product
#print axioms actual_product_interaction
#print axioms actual_trace_product_interaction
end AdS5CFT4.SUSY.FullMixed
