import AdS5CFT4.Gauge.ChaosEulerRows
import Mathlib.Analysis.Normed.Operator.Prod
/-! # Holomorphic regular-singular initial data with radial equations -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Euler
open Complex Set Filter
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.VectorShear (zero)
open scoped Topology ContDiff
structure Data where
  c:ℂ
  init:ℂ
  a:S
  b:S
  c₁:S
  d:S
  forcing:S
  stable:S
  at_tip:S
def OK {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (d:E→Data) (z:E):Prop:=
  ContDiffAt ℂ ω (fun p=>(d p).c) z ∧ ContDiffAt ℂ ω (fun p=>(d p).init) z ∧
  ContDiffAt ℂ ω (fun p=>(d p).a) z ∧ ContDiffAt ℂ ω (fun p=>(d p).b) z ∧
  ContDiffAt ℂ ω (fun p=>(d p).c₁) z ∧ ContDiffAt ℂ ω (fun p=>(d p).d) z ∧
  ContDiffAt ℂ ω (fun p=>(d p).forcing) z ∧ ContDiffAt ℂ ω (fun p=>(d p).stable) z ∧
  ContDiffAt ℂ ω (fun p=>(d p).at_tip) z
def operator (m:ℕ) (σ:ℝ) (A:Data):=step m σ A.c A.a A.b A.c₁ A.d
def input (m:ℕ) (σ:ℝ) (A:Data):=load m σ A.init A.forcing A.stable A.at_tip
def sol (m:ℕ) (σ:ℝ) (d:Data):X:=
  let U:=solution (operator m σ d) (input m σ d)
  (P σ U,Q σ U)
def Law (m:ℕ) (d:Data) (y:X):Prop:=
  y.1=ContinuousMap.const _ d.init+rawPrim 0 (d.forcing+d.a*y.1+d.b*y.2) ∧
  y.2=mean m (d.at_tip+d.c•y.2)+rawPrim (m+1) (d.stable+d.c₁*y.1+d.d*y.2)
private theorem prod_inclusions (r q:Row) : r.prod q=
    (ContinuousLinearMap.inl ℂ S S).comp r + (ContinuousLinearMap.inr ℂ S S).comp q:=by
  apply ContinuousLinearMap.ext;intro y
  exact Prod.ext (add_zero _).symm (zero_add _).symm
private theorem near_small {E F:Type*} [TopologicalSpace E] [SeminormedAddCommGroup F]
    {g:E→F} {z:E} (c:ContinuousAt g z) (h:‖g z‖<1):
    ∀ᶠ p in 𝓝 z,‖g p‖<1:=c.norm.tendsto.eventually (Iio_mem_nhds h)
set_option maxHeartbeats 600000 in
theorem family {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (m:ℕ) (d:E→Data) (z:E)
    (O:OK d z) (c0:‖(d z).c‖<1):
    ∃σ:ℝ, ContDiffAt ℂ ω (fun p=>sol m σ (d p)) z ∧
      ∀ᶠ p in 𝓝 z,Law m (d p) (sol m σ (d p)):=by
  rcases O with ⟨c,b,A,B,C,D,F,G,H⟩
  obtain ⟨σ,pos,s⟩:=choose_weight m c0 (d z).a (d z).b (d z).c₁ (d z).d
  have rowH {a g:E→S} (a0:ContDiffAt ℂ ω a z) (g0:ContDiffAt ℂ ω g z):
      ContDiffAt ℂ ω (fun p=>row (a p) (g p)) z:=by unfold row mulOp;fun_prop
  have W:ContDiffAt ℂ ω (fun p=>operator m σ (d p)) z:=by
    have U:=rowH A B;have V:=rowH C D
    have U1:ContDiffAt ℂ ω (fun p=>(prim 0 σ).comp (row (d p).a (d p).b)) z :=contDiffAt_const.clm_comp U
    have K:ContDiffAt ℂ ω (fun p=>ContinuousMap.const (AdS5CFT4.Gauge.ShearVolterra.Seg) (d p).c) z:=
      ((ContinuousLinearMap.const ℂ AdS5CFT4.Gauge.ShearVolterra.Seg):ℂ→L[ℂ] S).contDiff.contDiffAt.comp z c
    let L:Op:=((damp m σ).comp snd).prod 0
    have rowK:=rowH K (show ContDiffAt ℂ ω (fun _ : E=>(0:S)) z from contDiffAt_const)
    have cs0:ContDiffAt ℂ ω (fun p=>(row (ContinuousMap.const _ (d p).c) 0).comp L) z:=rowK.clm_comp contDiffAt_const
    have eq:(fun p:E=>(row (ContinuousMap.const _ (d p).c) 0).comp L)=(fun p:E=>(d p).c•(damp m σ).comp snd):=by
      funext p;apply ContinuousLinearMap.ext;intro x;ext t
      simp [row,mulOp,L,fst,snd,ContinuousLinearMap.comp_apply]
    have cs : ContDiffAt ℂ ω (fun p=>(d p).c•(damp m σ).comp snd) z :=eq ▸ cs0
    have V1:ContDiffAt ℂ ω (fun p=>(prim (m+1) σ).comp (row (d p).c₁ (d p).d)+(d p).c•(damp m σ).comp snd) z:=(contDiffAt_const.clm_comp V).add cs
    unfold operator step;simp only [prod_inclusions];exact ((contDiffAt_const.clm_comp U1).add (contDiffAt_const.clm_comp V1))
  have In:ContDiffAt ℂ ω (fun p=>input m σ (d p)) z:=by
    have K:ContDiffAt ℂ ω (fun p=>ContinuousMap.const (AdS5CFT4.Gauge.ShearVolterra.Seg) (d p).init) z:=((ContinuousLinearMap.const ℂ AdS5CFT4.Gauge.ShearVolterra.Seg):ℂ→L[ℂ] S).contDiff.contDiffAt.comp z b
    unfold input load;fun_prop
  have Sol:=analytic_solution (p:=z) (T:=fun p=>operator m σ (d p)) (J:=fun p=>input m σ (d p)) (show ‖operator m σ (d z)‖<1 from s) W In
  refine ⟨σ,?_,?_⟩
  · exact (contDiffAt_const.mul (contDiffAt_fst.comp z Sol)).prodMk (contDiffAt_const.mul (contDiffAt_snd.comp z Sol))
  · have nt:‖operator m σ (d z)‖<1:=s
    have ev:∀ᶠ p in 𝓝 z,‖operator m σ (d p)‖<1:=near_small (g:=fun p=>operator m σ (d p)) W.continuousAt nt
    filter_upwards [ev] with p hp
    let A:=d p
    have F0:=fixed (T:=operator m σ A) hp (input m σ A)
    exact direct m σ A.c A.init A.a A.b A.c₁ A.d A.forcing A.stable A.at_tip (U:=solution (operator m σ A) (input m σ A)) F0
theorem tip {m:ℕ} {d:Data} {v:X} (h:Law m d v):
    v.1 zero=d.init ∧ ((m+1:ℂ)-d.c)*v.2 zero=d.at_tip zero:=by
  constructor
  · have e:=congrArg (fun Y:S=>Y zero) h.1;simpa [rawPrim,zero,xM] using e
  · have e:=congrArg (fun Y:S=>Y zero) h.2
    change v.2 zero=mean m (d.at_tip+d.c•v.2) zero+(0:ℂ)*_ at e
    rw [mean0,zero_mul,add_zero] at e
    have n:(m+1:ℂ)≠0:=by exact_mod_cast (Nat.succ_ne_zero m)
    have k: v.2 zero*(m+1) = d.at_tip zero+d.c*v.2 zero := (eq_div_iff n).mp e
    linear_combination k
#print axioms family
end AdS5CFT4.Gauge.Chaos.Euler
