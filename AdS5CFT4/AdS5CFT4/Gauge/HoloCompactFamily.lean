import AdS5CFT4.Gauge.UniformFamilyAnalytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Sequences
noncomputable section
namespace AdS5CFT4.Gauge.HoloFamily
open Set Filter
open scoped Topology
variable {K V:Set ℂ} [CompactSpace K]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
def extend(f:C(K,E))(z:ℂ):E:=by classical exact if h:z∈K then f ⟨z,h⟩ else 0
theorem extend_mem(f:C(K,E)){z:ℂ}(hz:z∈K):extend f z=f ⟨z,hz⟩:=by classical simp [extend,hz]
theorem extend_zero:extend (0:C(K,E))=(0:ℂ→E):=by
  classical
  funext z;by_cases H:z∈K <;>simp [extend,H]
theorem extend_add(f g:C(K,E)):extend (f+g)=extend f+extend g:=by
  classical
  funext z;by_cases H:z∈K <;>simp [extend,H]
theorem extend_smul(c:ℂ)(f:C(K,E)):extend (c • f)=c • extend f:=by
  classical
  funext z;by_cases H:z∈K <;>simp [extend,H]
def holoSubmodule(K V:Set ℂ)[CompactSpace K](E:Type*)[NormedAddCommGroup E][NormedSpace ℂ E]:Submodule ℂ C(K,E) where
  carrier:={f|DifferentiableOn ℂ (extend f) V}
  zero_mem':=by change DifferentiableOn ℂ (extend (0:C(K,E))) V;rw [extend_zero];exact differentiableOn_const (c := (0:E))
  add_mem':=by intro f g F G;change DifferentiableOn ℂ (extend _) V;rw [extend_add];exact F.add G
  smul_mem':=by intro c f F;change DifferentiableOn ℂ (extend _) V;rw [extend_smul];exact F.const_smul c
abbrev Holo(K V:Set ℂ)[CompactSpace K](E:Type*)[NormedAddCommGroup E][NormedSpace ℂ E]:Type _ := ↥(holoSubmodule K V E)
theorem holo_closed[CompleteSpace E](VK:V⊆K)(hV:IsOpen V):IsClosed (holoSubmodule K V E:Set C(K,E)):=by
  apply IsSeqClosed.isClosed
  intro u f U F
  have W:=Metric.tendstoUniformly_iff.mp (ContinuousMap.tendsto_iff_tendstoUniformly.mp F)
  have L:TendstoUniformlyOn (fun n=>extend (u n)) (extend f) atTop V:=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    filter_upwards [W ε ep] with n hn
    intro z hz
    rw [extend_mem _ (VK hz),extend_mem _ (VK hz)]
    exact hn ⟨z,VK hz⟩
  exact L.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall U) hV
theorem holo_complete[CompleteSpace E](VK:V⊆K)(hV:IsOpen V):CompleteSpace (Holo K V E):=
  (holo_closed (E:=E) VK hV).completeSpace_coe
def evalLin(q:K):Holo K V E→ₗ[ℂ]E where
  toFun:=fun f=>f.1 q
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def evalCLM(q:K):Holo K V E→L[ℂ]E:= (evalLin (V:=V) (E:=E) q).mkContinuous 1
  (fun f:Holo K V E=>by rw [one_mul];exact ContinuousMap.norm_coe_le_norm f.1 q)
theorem eval_at(q:K)(f:Holo K V E):evalCLM q f=f.1 q:=rfl
#print axioms holo_closed
#print axioms holo_complete
end AdS5CFT4.Gauge.HoloFamily
