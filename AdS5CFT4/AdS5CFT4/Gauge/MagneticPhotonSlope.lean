import AdS5CFT4.Gauge.MagneticPhotonUVReadout
/-! Necessary magnetic diffusion slope in a genuine differentiable
mixed transverse photon branch through zero momentum. Prove this
using the actual renormalized current asymptotics; no assertion
of existence of the mixed pole family from the necessary slope
alone. At fixed horizon-scale scheme ε=e_b²L/g5². -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticPhoton
open Complex Filter Set
open scoped Topology

theorem actual_mixed_slope {l:ℂ→ℂ}{a ε:ℂ}(ep:ε≠0)
    (zero:Tendsto l (𝓝[≠] (0:ℂ)) (𝓝 0))
    (slope:Tendsto (fun p=>l p/p) (𝓝[≠] (0:ℂ)) (𝓝 a))
    (mixed:∀ᶠ p:ℂ in 𝓝[≠] 0,(l p^2+p)*source (l p,p)+ε*renormalized (l p,p)=0):
    a= -1/ε:=by
  have Id:Tendsto (fun p:ℂ=>p) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have P:=zero.prodMk_nhds Id
  have A:Tendsto (fun p=>source (l p,p)) (𝓝[≠] 0) (𝓝 1):=by
    simpa [source_zero,Function.comp_def] using (source_smooth good_zero).continuousAt.tendsto.comp P
  have U:=actual_remainder_limits.1.comp P
  have V:=actual_remainder_limits.2.comp P
  let f:=fun p:ℂ=>(l p*(l p/p)+1)*source (l p,p)+
    ε*(l p/p+(l p/p)*(∫t in (0:ℝ)..1,remW (l p,p) t)+(∫t in (0:ℝ)..1,remA (l p,p) t))
  have T:Tendsto f (𝓝[≠] 0) (𝓝 (1+ε*a)):=by
    have D:=(((zero.mul slope).add_const 1).mul A).add
      (((slope.add (slope.mul U)).add V).const_mul ε)
    simpa [f,Function.comp_def] using D
  have E:f=ᶠ[𝓝[≠] 0] (fun _=>0):=by
    filter_upwards [mixed,self_mem_nhdsWithin] with p h hp
    have pn:p≠0:=hp
    have H:=congrArg (fun z:ℂ=>z/p) h
    unfold renormalized finFlux at H
    dsimp only [Prod.fst,Prod.snd] at H
    unfold f
    field_simp [pn] at H ⊢
    linear_combination H
  have T0:Tendsto f (𝓝[≠] 0) (𝓝 0):=tendsto_const_nhds.congr' E.symm
  have Q:=tendsto_nhds_unique T T0
  apply (eq_div_iff ep).mpr
  linear_combination Q

theorem physical_diffusion_scale {L H T g2 eb2:ℝ}
    (lp:0<L)(Hp:0<H)(gp:0<g2)(ep:0<eb2)
    (T0:T=H/(Real.pi*L^2)):
    let σ:=H/(L*g2)
    let ε:=eb2*L/g2
    (L^2/H)/ε=1/(eb2*σ):=by
  intro σ ε
  dsimp [σ,ε]
  field_simp [lp.ne',Hp.ne',gp.ne',ep.ne'] <;>ring

#print axioms actual_mixed_slope
#print axioms physical_diffusion_scale
end AdS5CFT4.Gauge.MagneticPhoton
