import AdS5CFT4.Localization.CircleLadderTriangle
/-! Actual planar two-rung ordered integrals on a finite circle, with a
continuous translation-invariant two-point kernel. Every change of the
ordered integration region is genuine triangular Fubini. -/
noncomputable section
open Real Set MeasureTheory intervalIntegral
namespace AdS5CFT4.Localization.CircleLadder
def prim(f:ℝ→ℝ)(x:ℝ):ℝ:=∫t in (0:ℝ)..x,f t
theorem prim_cont {f:ℝ→ℝ}(C:Continuous f):Continuous (prim f):=
  (differentiable_integral_of_continuous C).continuous
theorem prim_D {f:ℝ→ℝ}(C:Continuous f)(x:ℝ):HasDerivAt (prim f) (f x) x:=
  integral_hasDerivAt_right (C.intervalIntegrable _ _) C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
theorem prim_zero(f:ℝ→ℝ):prim f 0=0:=by simp [prim]
theorem sub_primitive(f:ℝ→ℝ)(a b:ℝ):
    (∫y in a..b,f (b-y))=prim f (b-a):=by
  rw [integral_comp_sub_left f b,sub_self];rfl
theorem shift_primitive(f:ℝ→ℝ)(a b:ℝ):
    (∫y in a..b,f (y-a))=prim f (b-a):=by
  rw [integral_comp_sub_right f a,sub_self];rfl
def pair12(f:ℝ→ℝ)(T:ℝ):ℝ:=
  ∫t₁ in (0:ℝ)..T,∫t₂ in (0:ℝ)..t₁,∫t₃ in (0:ℝ)..t₂,∫t₄ in (0:ℝ)..t₃,
    f (t₁-t₂)*f (t₃-t₄)
def pair14(f:ℝ→ℝ)(T:ℝ):ℝ:=
  ∫t₁ in (0:ℝ)..T,∫t₂ in (0:ℝ)..t₁,∫t₃ in (0:ℝ)..t₂,∫t₄ in (0:ℝ)..t₃,
    f (t₁-t₄)*f (t₂-t₃)
theorem pair12_reduce {f:ℝ→ℝ}(C:Continuous f){T:ℝ}(T0:0≤T):
    pair12 f T=∫x in (0:ℝ)..T,prim f (T-x)*prim (prim f) x:=by
  have H(a b c:ℝ):(∫d in (0:ℝ)..c,f (a-b)*f (c-d))=f (a-b)*prim f c:=by
    rw [intervalIntegral.integral_const_mul,sub_primitive,sub_zero]
  unfold pair12
  simp_rw [H,intervalIntegral.integral_const_mul]
  change (∫a in (0:ℝ)..T,∫b in (0:ℝ)..a, f (a-b)*prim (prim f) b)=_
  have J:=triangle_swap (fun p:ℝ×ℝ↦f (p.1-p.2)*prim (prim f) p.2)
    ((C.comp (continuous_fst.sub continuous_snd)).mul ((prim_cont (prim_cont C)).comp continuous_snd)) T0
  rw [J]
  apply integral_congr;intro x _;dsimp only
  rw [intervalIntegral.integral_mul_const,shift_primitive]
theorem ordered_double_shift(f:ℝ→ℝ)(a b:ℝ):
    (∫x in a..b,∫y in a..x,f (x-y))=prim (prim f) (b-a):=by
  simp_rw [sub_primitive,shift_primitive]
theorem inner14 {f:ℝ→ℝ}(C:Continuous f){a b:ℝ}(A:0≤a)(AB:a≤b):
    (∫c in (0:ℝ)..a,∫d in (0:ℝ)..c,f (b-d)*f (a-c))=
      ∫d in (0:ℝ)..a,f (b-d)*prim f (a-d):=by
  have H:=triangle_swap (fun p:ℝ×ℝ↦f (b-p.2)*f (a-p.1))
    (by fun_prop) A
  rw [H]
  apply integral_congr;intro d _;dsimp only
  rw [intervalIntegral.integral_const_mul,sub_primitive]
theorem pair14_reduce1 {f:ℝ→ℝ}(C:Continuous f){T:ℝ}(T0:0≤T):
    pair14 f T=∫a in (0:ℝ)..T,∫d in (0:ℝ)..a,f (a-d)*prim (prim f) (a-d):=by
  unfold pair14
  apply integral_congr;intro a A;dsimp only
  rw [uIcc_of_le T0] at A
  have J:(∫b in (0:ℝ)..a,∫c in (0:ℝ)..b,∫d in (0:ℝ)..c,f (a-d)*f (b-c))=
      ∫b in (0:ℝ)..a,∫d in (0:ℝ)..b,f (a-d)*prim f (b-d):=by
    apply integral_congr;intro b B;rw [uIcc_of_le A.1] at B
    exact inner14 C B.1 B.2
  rw [J]
  have F:Continuous (fun p:ℝ×ℝ↦f (a-p.2)*prim f (p.1-p.2)):=
    (C.comp (by fun_prop)).mul ((prim_cont C).comp (by fun_prop))
  have K:=triangle_swap _ F A.1
  rw [K]
  apply integral_congr;intro d _;dsimp only
  rw [intervalIntegral.integral_const_mul,shift_primitive]
theorem pair14_reduce {f:ℝ→ℝ}(C:Continuous f){T:ℝ}(T0:0≤T):
    pair14 f T=∫x in (0:ℝ)..T,(T-x)*f x*prim (prim f) x:=by
  let h:=fun x↦f x*prim (prim f) x
  have H:Continuous h:=C.mul (prim_cont (prim_cont C))
  rw [pair14_reduce1 C T0]
  change (∫a in (0:ℝ)..T,∫d in (0:ℝ)..a,h (a-d))=_
  simp_rw [sub_primitive,sub_zero]
  have J:=triangle_swap (fun p:ℝ×ℝ↦h p.2) (H.comp continuous_snd) T0
  unfold prim
  rw [J]
  apply integral_congr;intro x _;dsimp only
  rw [intervalIntegral.integral_const];simp only [smul_eq_mul];unfold h prim;ring
#print axioms pair12_reduce
#print axioms pair14_reduce
end AdS5CFT4.Localization.CircleLadder
