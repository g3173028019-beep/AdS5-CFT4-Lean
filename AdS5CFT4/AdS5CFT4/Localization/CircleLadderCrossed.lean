import AdS5CFT4.Localization.CircleLadderReduced
/-! The actual third (crossed) scalar ladder, before its nonplanar color
weight. Its ordered-domain sum rule needs no reflection or cyclic ansatz. -/
noncomputable section
open Real Set MeasureTheory intervalIntegral
namespace AdS5CFT4.Localization.CircleLadder
def pair13(f:ℝ→ℝ)(T:ℝ):ℝ:=
  ∫a in (0:ℝ)..T,∫b in (0:ℝ)..a,∫c in (0:ℝ)..b,∫d in (0:ℝ)..c,
    f (a-c)*f (b-d)
theorem primitive_difference {f:ℝ→ℝ}(C:Continuous f)(a b:ℝ):
    (∫x in (0:ℝ)..b,f (a-x))=prim f a-prim f (a-b):=by
  rw [integral_comp_sub_left f a,sub_zero]
  have H:=integral_add_adjacent_intervals (μ:=volume) (C.intervalIntegrable 0 (a-b)) (C.intervalIntegrable (a-b) a)
  unfold prim
  linarith
theorem inner13 {f:ℝ→ℝ}(C:Continuous f){a:ℝ}(A:0≤a):
    (∫b in (0:ℝ)..a,∫c in (0:ℝ)..b,∫d in (0:ℝ)..c,f (a-c)*f (b-d))=
    ∫c in (0:ℝ)..a,f (a-c)*(prim (prim f) a-prim (prim f) c-prim (prim f) (a-c)):=by
  simp_rw [intervalIntegral.integral_const_mul,primitive_difference C]
  rw [triangle_swap (fun p:ℝ×ℝ↦f (a-p.2)*(prim f p.1-prim f (p.1-p.2)))
    ((C.comp (continuous_const.sub continuous_snd)).mul
      (((prim_cont C).comp continuous_fst).sub ((prim_cont C).comp (continuous_fst.sub continuous_snd)))) A]
  apply integral_congr;intro c _;dsimp only
  have D:Continuous (fun x:ℝ↦prim f (x-c)):=(prim_cont C).comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((prim_cont C).intervalIntegrable _ _)
    (D.intervalIntegrable _ _),shift_primitive]
  have H:=integral_add_adjacent_intervals (μ:=volume) ((prim_cont C).intervalIntegrable 0 c)
    ((prim_cont C).intervalIntegrable c a)
  unfold prim at H ⊢
  congr 1
  linarith
theorem pair13_reduce {f:ℝ→ℝ}(C:Continuous f){T:ℝ}(T0:0≤T):
    pair13 f T=∫a in (0:ℝ)..T,∫c in (0:ℝ)..a,
      f (a-c)*(prim (prim f) a-prim (prim f) c-prim (prim f) (a-c)):=by
  unfold pair13
  apply integral_congr;intro a A
  rw [uIcc_of_le T0] at A
  exact inner13 C A.1
#print axioms pair13_reduce
end AdS5CFT4.Localization.CircleLadder
