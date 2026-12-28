import AdS5CFT4.Gauge.RDiffusionLog
import AdS5CFT4.Gauge.RDiffusionPole

/-! # True complex R-diffusion pole through fourth order in momentum
For λ=sL²/H, p=k²L⁴/H², λ=−p/2−(log 2)p²/8+o(p²).
Equivalently w=ω/(2πT) = −i q²−i(log 2)q⁴+o(q⁴).
Unlike the energy diffusion channel this moment has no additional rational term. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDiff
open Complex Set Filter
open BulkSound (S EndS primitive)
open RadialMoment (weighted)
open scoped Topology ContDiff

def firstW (l p:ℂ):S:=(Ring.inverse (1-iter l p)) (fluxOp 1)
private theorem scaled_W (l p:ℂ):W l p=p•firstW l p:=by unfold W firstW;rw [map_smul]
private theorem firstW0:firstW 0 0=fluxOp 1:=by
  have z:iter 0 0=0:=by ext X x;change (0:ℂ)*_+0*_+0*_=0;ring
  have b:((1:EndS)-iter 0 0)=(1:EndS):=by rw [z];ext X x;change X x-0=X x;exact sub_zero _
  rw [firstW,b,Ring.inverse_one];rfl
private theorem firstW_cont:ContinuousAt (fun z:RPars=>firstW z.2 z.1) (0,0):=by
  have K:ContDiffAt ℂ ω (fun u:RPars=>(1:EndS)-iter u.2 u.1) (0,0):=by unfold iter;fun_prop
  have G:IsUnit ((1:EndS)-iter 0 0):=center.2.2.2
  have iv:ContDiffAt ℂ ω (@Ring.inverse EndS _) (↑G.unit:EndS):=(analyticAt_inverse (A:=EndS) (𝕜:=ℂ) G.unit).contDiffAt
  rw [G.unit_spec] at iv
  exact ((iv.comp (0,0) K).clm_apply (contDiffAt_const (c:=fluxOp (1:S)))).continuousAt

private theorem correct_eq {l p m t:ℂ} (e:l*(1+p*m)+p*(1/2+p*t)=0) (n:p≠0) (d:1+p*m≠0):
    (l+p/2)/p^2=(m/2-t)/(1+p*m):=by
  apply (div_eq_div_iff (pow_ne_zero _ n) d).mpr;linear_combination e

theorem diffusion_quartic {l:ℂ→ℂ} (t:Tendsto l (𝓝 0) (𝓝 0)) (E:∀ᶠ p in 𝓝 (0:ℂ),ev (l p) p=0):
    Tendsto (fun p=>(l p+p/2)/p^2) (𝓝[≠] 0) (𝓝 (-(Real.log 2:ℂ)/8)):=by
  have Id:Tendsto (id:ℂ→ℂ) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have path:Tendsto (fun p:ℂ=>(p,l p)) (𝓝[≠] 0) (𝓝 (0,0)):=Id.prodMk_nhds (t.mono_left nhdsWithin_le_nhds)
  let K:=fun p:ℂ=>firstW (l p) p
  have C:Tendsto K (𝓝[≠] 0) (𝓝 (fluxOp 1)):=by
    simpa only [K,Function.comp_def,firstW0] using firstW_cont.tendsto.comp path
  have m:=(weighted 1).continuous.continuousAt.tendsto.comp C
  have q:=(weighted 1).continuous.continuousAt.tendsto.comp (primitive.continuous.continuousAt.tendsto.comp C)
  have D:Tendsto (fun p:ℂ=>1+p*(weighted 1 (K p))) (𝓝[≠] 0) (𝓝 1):=by
    simpa only [id_eq,Function.comp_def,zero_mul,add_zero] using (tendsto_const_nhds (x:=(1:ℂ))).add (Id.mul m)
  have R:=((m.div_const 2).sub q).div D one_ne_zero
  have J:Tendsto (fun p:ℂ=>(weighted 1 (K p)/2-weighted 1 (primitive (K p)))/(1+p*weighted 1 (K p))) (𝓝[≠] 0) (𝓝 (-(Real.log 2:ℂ)/8)):=by
    simpa only [Function.comp_def,Pi.div_def,first_moment,div_one] using R
  apply J.congr';filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds E,D.eventually_ne one_ne_zero] with p n e d
  change p≠0 at n
  rw [ev_decompose, Q,scaled_W,map_smul,map_add,map_smul,map_smul,RadialMoment.weighted_one] at e
  apply (correct_eq (l:=l p) (p:=p) (m:=weighted 1 (K p)) (t:=weighted 1 (primitive (K p))) ?_ n d).symm
  norm_num at e;exact e
#print axioms diffusion_quartic
end AdS5CFT4.Gauge.RDiff
