import AdS5CFT4.Gauge.STUGaugedPlasmaAsymptotic
import AdS5CFT4.Gauge.STUGaugedPlasmaActualMode
/-! The actual physical densities/absorption give three distinct
weak-coupling branches whose damping constants are strictly
positive. At positive real e every sufficiently near branch
corresponds to a reconstructed genuine homogeneous Maxwell
source/medium current/velocity mode of the stated EFT. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGaugedPlasma
open Real Complex Filter Set
open AdS5CFT4.Moduli.STU
open scoped Topology
def satisfies(S:Sigma)(n:R2)(w e:ℝ)(s:ℂ):Prop:=
    ∃v:ℂ,∃a:C2,packMode v (fun i=>efield s (a i)/(e:ℂ))≠0∧
      (w:ℂ)*s*v=momentumForce n (fun i=>efield s (a i))∧
      ∀i:Fin 2,∀t j,mixed e (n i:ℂ)
        (currentLaw S n (fun j=>efield s (a j)) v i) s (a i) t j=0

theorem physical_Gap_and_rates {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)
    (T:0<Temp Q 1 h)(H:0<Q 0∨0<Q 1):
    0<gap (density Q G h) (w Q G h)∧
    0<ac (sigma Q G h) (density Q G h)∧0<dc (sigma Q G h) (density Q G h):=by
  have C:=actual_gauged_charge_nonzero gp hp qp H
  have N:=n_pos _ C
  have A:=n_and_perp_positive (sigma Q G h) (density Q G h) C (actual_projected_pos gp hp qp T)
  exact ⟨gap_pos _ _ (STUCyclotron.physical_w_positive gp hp qp) C,
    div_pos A.1 (by positivity),div_pos A.2 N⟩

theorem physical_three_local_branches {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)
    (T:0<Temp Q 1 h)(H:0<Q 0∨0<Q 1):
    let S:=sigma Q G h
    let n:=density Q G h
    let W:=w Q G h
    let R:ℂ:=Complex.I*(gap n W:ℂ)
    ∃ plus minus slow:ℂ→ℂ,
    plus 0=R∧minus 0= -R∧slow 0=0∧
    HasDerivAt plus (-(ac S n:ℝ)) 0∧HasDerivAt minus (-(ac S n:ℝ)) 0∧
    HasDerivAt slow (-(dc S n:ℝ)) 0∧
    (∀ᶠ e:ℝ in 𝓝[>] 0,
      (plus e≠minus e∧plus e≠slow e∧minus e≠slow e)∧
      (∀ell:ℂ,ell∈({plus (e:ℂ),minus (e:ℂ),slow (e:ℂ)}:Set ℂ)→
        ((e:ℂ)*ell).re<0∧satisfies S n W e ((e:ℂ)*ell))):=by
  dsimp only
  let S:=sigma Q G h
  let n:=density Q G h
  let W:=w Q G h
  let R:ℂ:=Complex.I*(gap n W:ℂ)
  have wp:0<W:=STUCyclotron.physical_w_positive gp hp qp
  have np:n≠0:=actual_gauged_charge_nonzero gp hp qp H
  have gp0:=gap_pos n W wp np
  obtain ⟨plus,P0,Pd,Pe⟩:=genuine_plasmon S n W wp np 1 (by norm_num)
  obtain ⟨minus,M0,Md,Me⟩:=genuine_plasmon S n W wp np (-1) (by norm_num)
  obtain ⟨slow,D0,Dd,De⟩:=genuine_slow_branch S n W wp np
  have P0':plus 0=R:=by simpa [R] using P0
  have M0':minus 0= -R:=by simpa [R] using M0
  have PC:ContinuousAt plus 0:=Pd.continuousAt
  have MC:ContinuousAt minus 0:=Md.continuousAt
  have DC:ContinuousAt slow 0:=Dd.continuousAt
  have sep0:R≠0:=mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr gp0.ne')
  have sep1:R≠ -R:=by
    intro z
    apply sep0
    linear_combination (1/2:ℂ)*z
  have both:∀ᶠ e:ℂ in 𝓝 0,plus e≠minus e∧plus e≠slow e∧minus e≠slow e:=by
    have p:∀ᶠ e:ℂ in 𝓝 0,plus e-minus e≠0:=(PC.sub MC).eventually_ne (by simp only [Pi.sub_apply];rw [P0',M0'];exact sub_ne_zero.mpr sep1)
    have m:∀ᶠ e:ℂ in 𝓝 0,plus e-slow e≠0:=(PC.sub DC).eventually_ne (by simp only [Pi.sub_apply];rw [P0',D0,sub_zero];exact sep0)
    have d:∀ᶠ e:ℂ in 𝓝 0,minus e-slow e≠0:=(MC.sub DC).eventually_ne (by simp only [Pi.sub_apply];rw [M0',D0,sub_zero];exact neg_ne_zero.mpr sep0)
    filter_upwards [p,m,d] with e p m d
    exact ⟨sub_ne_zero.mp p,sub_ne_zero.mp m,sub_ne_zero.mp d⟩
  have T0:Tendsto (fun e:ℝ=>(e:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa using (continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  refine ⟨plus,minus,slow,P0',M0',D0,Pd,Md,Dd,?_⟩
  filter_upwards [T0.eventually Pe,T0.eventually Me,T0.eventually De,T0.eventually both,self_mem_nhdsWithin]
    with e p m d distinct (ep:0<e)
  refine ⟨distinct,?_⟩
  intro ell member
  have E:polynomial S n W e ell=0:=by
    simp only [mem_insert_iff,mem_singleton_iff] at member
    rcases member with A|A|A
    · rw [A];exact p
    · rw [A];exact m
    · rw [A];exact d
  exact physical_actual_mode gp hp qp T ep H ell E

#print axioms physical_Gap_and_rates
#print axioms physical_three_local_branches
end AdS5CFT4.Gauge.STUGaugedPlasma
