import AdS5CFT4.Perturbative.FluxTubeCollisionGaussIdentity
import AdS5CFT4.Perturbative.FluxTubeCollisionReadout
import AdS5CFT4.SUSY.GaussEquation

/-! Bind the actual Euler remainder and unique scattering readout
to the source's ordinary ₂F₁ collision wave in its physical signed
separation coordinate. The same actual analytic partial wave
satisfies Gauss' ODE with independently proved derivatives on
the interior disk. No change of microscopic transfer input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Collision
open Real Filter Set
open scoped Topology ENNReal
open AdS5CFT4.Perturbative.FluxTube.Heptagon

def sourcePartial(u v:ℝ)(x:ℂ):ℂ:=
    ₂F₁ (plus (u:ℂ)) (minus (v:ℂ)) (plus (u:ℂ)+minus (v:ℂ)) x
def sourceWave(s:ℂ)(u v σ:ℝ):ℂ:=
    wave (2*u) σ*sourcePartial u v (exp (2*σ):ℂ)+
      s*wave (2*v) σ*sourcePartial v u (exp (2*σ):ℂ)
def distanceParam(σ:ℝ):ℝ:= - log (1-exp (2*σ))

theorem source_partial_jet(u v:ℝ){x:ℂ}(X:‖x‖ₑ<1):
    let a:=plus (u:ℂ)
    let b:=minus (v:ℂ)
    x*(1-x)*deriv (deriv (sourcePartial u v)) x+
      (a+b-(a+b+1)*x)*deriv (sourcePartial u v) x-a*b*sourcePartial u v x=0:=by
  let a:=plus (u:ℂ)
  let b:=minus (v:ℂ)
  have A:=realPlus_pos u
  have B:=realMinus_pos v
  let p:=AdS5CFT4.SUSY.Blocks.gauss a b (a+b)
  have C:AdS5CFT4.SUSY.Blocks.Regular (a+b):=by
    intro n E
    have H:0<(a+b+(n:ℂ)).re:=by simp;linarith
    rw [E,Complex.zero_re] at H;exact (lt_irrefl _) H
  have radius:1≤p.radius:=AdS5CFT4.SUSY.Blocks.gauss_radius a b (a+b) C
  have rx:‖x‖ₑ<p.radius:=X.trans_le radius
  have D:=AdS5CFT4.SUSY.Blocks.slope_deriv p rx
  have H:∀ᶠ z in 𝓝 x,‖z‖ₑ<p.radius:=(isOpen_lt continuous_enorm continuous_const).mem_nhds rx
  have D₂:HasDerivAt (deriv p.sum) ((AdS5CFT4.SUSY.Blocks.slope (AdS5CFT4.SUSY.Blocks.slope p)).sum x) x:=
    (AdS5CFT4.SUSY.Blocks.slope_deriv (AdS5CFT4.SUSY.Blocks.slope p)
      (rx.trans_le (AdS5CFT4.SUSY.Blocks.slope_radius p))).congr_of_eventuallyEq
        (H.mono fun _ hz=>(AdS5CFT4.SUSY.Blocks.slope_deriv p hz).deriv)
  change x*(1-x)*deriv (deriv p.sum) x+(a+b-(a+b+1)*x)*deriv p.sum x-a*b*p.sum x=0
  rw [D₂.deriv,D.deriv]
  exact AdS5CFT4.SUSY.Blocks.gauss_ode a b (a+b) C X

theorem actual_source_coordinates {L:ℝ}(H:0<L)(s:ℂ)(u v:ℝ):
    sourceWave s u v (sep L)=collisionWave s u v L:=by
  have P:0<arg L:=by unfold arg;exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr H))
  have E:exp (2*sep L)=arg L:=by
    unfold sep
    rw [show 2*(log (1-exp (-L))/2)=log (1-exp (-L)) by ring]
    exact exp_log P
  unfold sourceWave sourcePartial collisionWave wavePart phase
  rw [E,←actual_hypergeom (realPlus_pos u) (realMinus_pos v) H.le,
    ←actual_hypergeom (realPlus_pos v) (realMinus_pos u) H.le]
  ring

theorem actual_distance {σ:ℝ}(S:σ<0):0<distanceParam σ∧sep (distanceParam σ)=σ:=by
  have X:0<exp (2*σ):=exp_pos _
  have Y:exp (2*σ)<1:=exp_lt_one_iff.mpr (by linarith)
  have P:0<1-exp (2*σ):=sub_pos.mpr Y
  have H:1-exp (2*σ)<1:=by linarith
  constructor
  · unfold distanceParam;exact neg_pos.mpr (log_neg P H)
  · unfold sep distanceParam
    rw [neg_neg,exp_log P,sub_sub_cancel,log_exp];ring

theorem distance_limit:Tendsto distanceParam (𝓝[<] (0:ℝ)) atTop:=by
  have C:Continuous (fun σ:ℝ=>1-exp (2*σ)):=by fun_prop
  have H:Tendsto (fun σ:ℝ=>1-exp (2*σ)) (𝓝[<] 0) (𝓝[>] (0:ℝ)):=by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (C.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ S
      change σ<0 at S
      exact sub_pos.mpr (exp_lt_one_iff.mpr (by linarith :2*σ<0))
  exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp H)

theorem sep_limit:Tendsto sep atTop (𝓝[<] (0:ℝ)):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have H:=tendsto_exp_neg_atTop_nhds_zero.const_sub 1
    unfold sep
    simpa using ((H.log (by norm_num))).div_const 2
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
    change sep L<0
    unfold sep
    apply div_neg_of_neg_of_pos _ (by norm_num)
    apply log_neg
    · exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr H))
    · linarith [exp_pos (-L)]

theorem actual_source_scattering {u v:ℝ}(D:u≠v):
    Tendsto (sourceWave (scattering u v) u v) (𝓝[<] (0:ℝ)) (𝓝 (R (scattering u v) u v)):=by
  apply ((actual_collision_regular D).comp distance_limit).congr'
  filter_upwards [self_mem_nhdsWithin] with σ S
  obtain ⟨P,Q⟩:=actual_distance S
  change collisionWave (scattering u v) u v (distanceParam σ)=_
  rw [←actual_source_coordinates P,Q]

theorem actual_source_uniqueness {u v:ℝ}(D:u≠v){s:ℂ}{M:ℝ}
    (H:∀ᶠ σ:ℝ in 𝓝[<] (0:ℝ),‖sourceWave s u v σ‖≤M):
    s=scattering u v:=by
  apply actual_collision_unique D
  filter_upwards [sep_limit.eventually H,eventually_gt_atTop (0:ℝ)] with L B P
  rw [←actual_source_coordinates P s u v];exact B

#print axioms source_partial_jet
#print axioms actual_source_scattering
#print axioms actual_source_uniqueness
end AdS5CFT4.Perturbative.FluxTube.Collision
