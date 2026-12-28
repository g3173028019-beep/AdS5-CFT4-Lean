import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Ring.Units
/-! Actual uniform analytic radial families with a compact
continuous charge parameter. The parameter is not required
to be differentiable (physical charges have square roots).
Analyticity is in the Banach algebra of continuous functions
on the compact parameter set, giving a common radial disk. -/
noncomputable section
namespace AdS5CFT4.Gauge.UniformRadial
open Real Complex Set Filter
open scoped Topology
variable {K:Type*} [TopologicalSpace K] [CompactSpace K]
def RA(f:ℝ→K→ℂ):Prop:=∃F:ℝ→C(K,ℂ),AnalyticAt ℝ F 0∧
  ∀ᶠ t in 𝓝 (0:ℝ),∀q:K,F t q=f t q
theorem RA.congr{f g:ℝ→K→ℂ}(H:RA f)(E:∀t q,f t q=g t q):RA g:=by
  obtain ⟨F,A,B⟩:=H
  exact ⟨F,A,B.mono fun t ht q=>(ht q).trans (E t q)⟩
theorem RA.const(f:K→ℂ)(C:Continuous f):RA (fun _=>f):=
  ⟨fun _=>⟨f,C⟩,analyticAt_const,Eventually.of_forall fun _ _=>rfl⟩
theorem RA.num(c:ℂ):RA (fun (_:ℝ) (_:K)=>c):=RA.const _ continuous_const
theorem RA.radial:RA (fun t:ℝ=>fun _:K=>(t:ℂ)):=by
  let c:ℂ→L[ℝ]C(K,ℂ):=ContinuousLinearMap.const ℝ K
  refine ⟨fun t=>c (t:ℂ),c.analyticAt _ |>.comp (Complex.ofRealCLM.analyticAt _),Eventually.of_forall fun _ _=>rfl⟩
theorem RA.add{f g:ℝ→K→ℂ}(H:RA f)(G:RA g):RA (fun t q=>f t q+g t q):=by
  obtain ⟨F,A,B⟩:=H
  obtain ⟨V,C,D⟩:=G
  refine ⟨fun t=>F t+V t,A.add C,?_⟩
  filter_upwards [B,D] with t b d q
  exact congrArg₂ (·+·) (b q) (d q)
theorem RA.neg{f:ℝ→K→ℂ}(H:RA f):RA (fun t q=>-f t q):=by
  obtain ⟨F,A,B⟩:=H
  exact ⟨fun t=>-F t,A.neg,B.mono fun t ht q=>congrArg Neg.neg (ht q)⟩
theorem RA.sub{f g:ℝ→K→ℂ}(H:RA f)(G:RA g):RA (fun t q=>f t q-g t q):=by
  simpa only [sub_eq_add_neg] using H.add G.neg
theorem RA.mul{f g:ℝ→K→ℂ}(H:RA f)(G:RA g):RA (fun t q=>f t q*g t q):=by
  obtain ⟨F,A,B⟩:=H
  obtain ⟨V,C,D⟩:=G
  refine ⟨fun t=>F t*V t,A.mul C,?_⟩
  filter_upwards [B,D] with t b d q
  exact congrArg₂ (·*·) (b q) (d q)
theorem RA.pow{f:ℝ→K→ℂ}(H:RA f)(n:ℕ):RA (fun t q=>f t q^n):=by
  obtain ⟨F,A,B⟩:=H
  exact ⟨fun t=>F t^n,A.pow n,B.mono fun t b q=>congrArg (·^n) (b q)⟩
theorem RA.inv{f:ℝ→K→ℂ}(H:RA f)(N:∀q,f 0 q≠0):RA (fun t q=>(f t q)⁻¹):=by
  obtain ⟨F,A,B⟩:=H
  have U:IsUnit (F 0):=(ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
    (fun q=>by rw [B.self_of_nhds q];exact N q)
  obtain ⟨u,hu⟩:=U
  have C:AnalyticAt ℝ Ring.inverse (F 0):=by rw [←hu];exact analyticAt_inverse u
  refine ⟨fun t=>Ring.inverse (F t),C.comp A,?_⟩
  have I:∀ᶠ t in 𝓝 (0:ℝ),IsUnit (F t):=
    A.continuousAt.tendsto (Units.isOpen.mem_nhds (show IsUnit (F 0) from ⟨u,hu⟩))
  filter_upwards [B,I] with t EQ U q
  have E:=Ring.inverse_mul_cancel (F t) U
  have V:=congrArg (fun f:C(K,ℂ)=>f q) E
  change Ring.inverse (F t) q*F t q=1 at V
  rw [EQ q] at V
  have Z:f t q≠0:=by intro Z;rw [Z,mul_zero] at V;exact zero_ne_one V
  exact eq_inv_of_mul_eq_one_left V
theorem RA.div{f g:ℝ→K→ℂ}(H:RA f)(G:RA g)(N:∀q,g 0 q≠0):RA (fun t q=>f t q/g t q):=by
  simpa only [div_eq_mul_inv] using H.mul (G.inv N)
theorem RA.sum{ι:Type*}(s:Finset ι)(f:ι→ℝ→K→ℂ)(H:∀i∈s,RA (f i)):RA (fun t q=>∑i∈s,f i t q):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (RA.num (K:=K) 0)
  | insert i s hi IH=>
    simp only [Finset.sum_insert hi]
    exact (H i (Finset.mem_insert_self ..)).add (IH fun j hj=>H j (Finset.mem_insert_of_mem hj))
#print axioms RA.inv
#print axioms RA.sum
end AdS5CFT4.Gauge.UniformRadial
