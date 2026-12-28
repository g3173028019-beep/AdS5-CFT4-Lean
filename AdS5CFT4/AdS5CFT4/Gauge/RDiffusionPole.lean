import AdS5CFT4.Gauge.RDiffusionDriven
import Mathlib.Analysis.Meromorphic.Basic

/-! # Genuine retarded density poles, including noncancellation and residue
The independent source field has a nonzero obstruction at l=p=0 while
the normalizable boundary density tends to one. The quotient therefore
has an actual simple complex pole. The frequency variable l is Laplace
frequency sL²/H rather than real Fourier frequency ω. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDiff
open Complex Set Filter
open Filter
open scoped Topology ContDiff
def derEv (z:RPars):=((fderiv ℂ (fun a:RPars=>ev a.2 a.1)) z) (0,1)
def residue (p l:ℂ):= -(drivenE l p)*(Q l p VectorShear.zero)/derEv (p,l)

private theorem dEv {l p:ℂ} (r:regular l p):HasDerivAt (fun s=>ev s p) (derEv (p,l)) l:=by
  have v:HasDerivAt (fun s:ℂ=>(p,s)) (0,1) l:=(hasDerivAt_const l p).prodMk (hasDerivAt_id' l)
  exact ((sm (z:=(p,l)) r).2.2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt l v

theorem dEv_zero: derEv (0,0)=1 :=by rw [derEv,ev_deriv.hasFDerivAt.fderiv];change (1:ℂ)+1/2*0=1;ring

/-- Analytic numerator, simple zero and a finite analytic contact term.
No uniform-in-parameter interchange or fit to finitely many momenta. -/
theorem simple_response {A N D:ℂ→ℂ} {b g:ℂ} (a:AnalyticAt ℂ A b) (n:AnalyticAt ℂ N b)
    (d:AnalyticAt ℂ D b) (zero:D b=0) (diff:HasDerivAt D g b) (ng:g≠0) :
    MeromorphicAt (fun z=>A z+N z/D z) b ∧
    Tendsto (fun z=>(z-b)*(A z+N z/D z)) (𝓝[≠] b) (𝓝 (N b/g)):=by
  refine ⟨a.meromorphicAt.add (n.meromorphicAt.div d.meromorphicAt),?_⟩
  have t:Tendsto (fun z=>D z/(z-b)) (𝓝[≠] b) (𝓝 g):=by
    apply diff.tendsto_slope.congr';filter_upwards with z;rw [slope_def_field,zero,sub_zero]
  have Z:Tendsto id (𝓝[≠] b) (𝓝 b):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h:=((Z.sub (tendsto_const_nhds (x:=b))).mul (a.continuousAt.continuousWithinAt (s:={b}ᶜ)).tendsto).add
    ((n.continuousAt.continuousWithinAt (s:={b}ᶜ)).tendsto.div t ng)
  rw [sub_self,zero_mul,zero_add] at h;apply h.congr'
  filter_upwards with z;simp only [id_eq,Pi.div_apply,div_div_eq_mul_div];ring

private theorem sliceS (p l:ℂ):ContDiffAt ℂ ω (fun s:ℂ=>(p,s)) l:=contDiffAt_const.prodMk contDiffAt_id
private theorem Dslice {p l:ℂ} (r:regular l p):AnalyticAt ℂ (fun x=>ev x p) l:=
  ((sm (z:=(p,l)) r).2.2.comp l (sliceS p l)).analyticAt
private theorem Nslice {p l:ℂ} (r:regular l p):AnalyticAt ℂ (fun x=> -(drivenE x p)*(Q x p VectorShear.zero)) l:=by
  have o:ContDiffAt ℂ ω (fun x:RPars=>Q x.2 x.1 VectorShear.zero) (p,l):=
    ((ContinuousMap.evalCLM ℂ VectorShear.zero):BulkSound.S→L[ℂ]ℂ).contDiff.contDiffAt.comp (p,l) (sm (z:=(p,l)) r).2.1
  exact (((sourced_sm (z:=(p,l)) r).1.neg.mul o).comp l (sliceS p l)).analyticAt
private theorem Aslice {p l:ℂ} (r:regular l p):AnalyticAt ℂ (fun x=>drivenQ x p VectorShear.zero) l:=
  ((sourced_sm (z:=(p,l)) r).2.comp l (sliceS p l)).analyticAt
private theorem quotient_eq (p:ℂ): (fun s=>finite s p)=(fun x=>drivenQ x p VectorShear.zero+(-(drivenE x p)*Q x p VectorShear.zero)/ev x p):=by
  funext x;unfold finite amplitude;rw [div_mul_eq_mul_div]
theorem pole_at {l p:ℂ} (r:regular l p) (e:ev l p=0) (n:derEv (p,l)≠0) :
    MeromorphicAt (fun s=>finite s p) l ∧ Tendsto (fun s=>(s-l)*finite s p) (𝓝[≠] l) (𝓝 (residue p l)) := by
  let f:ℂ→ℂ:=fun s=>finite s p
  change MeromorphicAt f l ∧ Tendsto (fun s=>(s-l)*f s) _ _
  rw [show f=_ from quotient_eq p]
  exact simple_response (A:=fun s=>drivenQ s p VectorShear.zero) (N:=fun s=> -(drivenE s p)*Q s p VectorShear.zero)
    (D:=fun s=>ev s p) (b:=l) (g:=derEv (p,l)) (Aslice r) (Nslice r) (Dslice r) e (dEv r) n

theorem retarded_branch :
    ∃ l:ℂ→ℂ,l 0=0 ∧ HasDerivAt l (-1/2) 0 ∧
      Tendsto (fun p=>residue p (l p)) (𝓝 0) (𝓝 1) ∧ ∀ᶠ p in 𝓝 (0:ℂ),
        (regular (l p) p ∧ ev (l p) p=0 ∧ Q (l p) p VectorShear.zero≠0) ∧ residue p (l p)≠0 ∧ MeromorphicAt (fun s=>finite s p) (l p) ∧
        Tendsto (fun s=>(s-l p)*finite s p) (𝓝[≠] l p) (𝓝 (residue p (l p))) := by
  obtain ⟨l,l0,d,roots,_⟩:=branch_exists
  have lt:Tendsto l (𝓝 0) (𝓝 0):=by simpa only [l0] using d.continuousAt.tendsto
  have pt:Tendsto (fun p:ℂ=>(p,l p)) (𝓝 0) (𝓝 (0,0)):=tendsto_id.prodMk_nhds lt
  have r:=center.2.2.2
  have T:ContinuousAt derEv (0,0):=((sm (z:=(0,0)) r).2.2.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have h:ContinuousAt (fun z:RPars=>Q z.2 z.1 VectorShear.zero) (0,0):=
    (ContinuousMap.evalCLM ℂ VectorShear.zero).continuous.continuousAt.comp (sm (z:=(0,0)) r).2.1.continuousAt
  have nz:derEv (0,0)≠0:=dEv_zero ▸ one_ne_zero
  have R:=((((sourced_sm (z:=(0,0)) r).1.continuousAt.neg).mul h).div T nz).tendsto.comp pt
  have rr:Tendsto (fun p=>residue p (l p)) (𝓝 0) (𝓝 (residue 0 0)):=R
  have e0:residue 0 0=1:=by rw [residue,center_source,center.2.1,dEv_zero];change -(-1:ℂ)*1/1=1;ring
  rw [e0] at rr
  refine ⟨l,l0,d,rr,?_⟩
  filter_upwards [roots,rr.eventually_ne one_ne_zero,pt.eventually (T.eventually_ne nz)] with p a ne b
  exact ⟨a,ne,pole_at a.1 a.2.1 b⟩
#print axioms retarded_branch
end AdS5CFT4.Gauge.RDiff
