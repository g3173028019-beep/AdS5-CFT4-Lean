import AdS5CFT4.Perturbative.GKPScalarChordLimit
import AdS5CFT4.Perturbative.GKPScalarFiniteGInverse

/-! Actual same physical momentum at weak-but-finite coupling.
Select uniquely only on the genuinely verified invertible chart.
The dependence on coupling is deduced from the actual momentum
equation and its measured chord, not a fixed-rapidity approximation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def momentumChart(g:ℝ):Prop:=(∀u:ℝ,1<deriv (holeMomentum g) u) ∧ Function.Bijective (holeMomentum g)

def fixedPhysicalRapidity(k g:ℝ):ℝ:=by
  classical
  exact if H:∃u:ℝ,holeMomentum g u=k then Classical.choose H else 0

theorem actual_momentum_chart_ball:
    ∃ d:ℝ,0<d∧∀a:ℝ,a∈Metric.ball 0 d→momentumChart a:=by
  have T:∀ᶠ g in 𝓝 (0:ℝ),momentumChart g:=
    actual_hole_momentum_chart.and actual_hole_momentum_bijection
  obtain ⟨d,D,S⟩:=Metric.mem_nhds_iff.mp T
  exact ⟨d,D,S⟩

theorem fixedRapidity_solves(k g:ℝ)(G:momentumChart g):
    holeMomentum g (fixedPhysicalRapidity k g)=k:=by
  have E:=G.2.2 k
  unfold fixedPhysicalRapidity
  rw [dif_pos E]
  exact Classical.choose_spec E

theorem actual_chart_expand{g:ℝ}(G:momentumChart g)(u v:ℝ):
    |v-u|≤|holeMomentum g v-holeMomentum g u|:=by
  have M:Monotone (fun u=>holeMomentum g u-u):=by
    apply (strictMono_of_deriv_pos ?_).monotone
    intro u
    have T:=(actual_GKP_momentum_derivative g u).sub (hasDerivAt_id u)
    rw [←(actual_GKP_momentum_derivative g u).deriv] at T
    change 0<deriv (holeMomentum g-id) u
    rw [T.deriv]
    linarith [G.1 u]
  by_cases U:u≤v
  · have P:=M U
    change holeMomentum g u-u≤holeMomentum g v-v at P
    rw [abs_of_nonneg (sub_nonneg.mpr U),abs_of_nonneg (by linarith : 0≤holeMomentum g v-holeMomentum g u)]
    linarith
  · have P:=M (le_of_not_ge U)
    change holeMomentum g v-v≤holeMomentum g u-u at P
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge U)),abs_of_nonpos (by linarith : holeMomentum g v-holeMomentum g u≤0)]
    linarith

theorem fixedRapidity_cont_at{k g:ℝ}(C:∀ᶠ a in 𝓝 g,momentumChart a)(G:momentumChart g):
    Tendsto (fixedPhysicalRapidity k) (𝓝 g) (𝓝 (fixedPhysicalRapidity k g)):=by
  let u:=fixedPhysicalRapidity k g
  have P:=fixedRapidity_solves k g G
  have T:=(actual_GKP_momentum_coupling_cont u).continuousAt (x:=g)
  have V:Tendsto (fun a:ℝ=>‖k-holeMomentum a u‖) (𝓝 g) (𝓝 0):=by
    have J:=(T.tendsto.const_sub k).norm
    change Tendsto _ _ (𝓝 ‖k-holeMomentum g u‖) at J
    change holeMomentum g u=k at P
    rwa [P,sub_self,norm_zero] at J
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ V
  filter_upwards [C] with a A
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _≤|holeMomentum a (fixedPhysicalRapidity k a)-holeMomentum a u|:=actual_chart_expand A u (fixedPhysicalRapidity k a)
    _=_:=by rw [fixedRapidity_solves k a A]

theorem actual_fixedRapidity_coupling_jet{k g:ℝ}(C:∀ᶠ a in 𝓝 g,momentumChart a)(G:momentumChart g):
    HasDerivAt (fixedPhysicalRapidity k)
      (-(deriv (fun a=>holeMomentum a (fixedPhysicalRapidity k g)) g)/
        pChord g (fixedPhysicalRapidity k g) (fixedPhysicalRapidity k g)) g:=by
  let u:=fixedPhysicalRapidity k g
  have D:0<pChord g u u:=by rw [pChord_diag_actual];exact zero_lt_one.trans (G.1 u)
  have P:holeMomentum g u=k:=fixedRapidity_solves _ _ G
  have A:Tendsto (fun h:ℝ=>g+h) (𝓝[≠] 0) (𝓝 g):=by
    have T:Tendsto (fun h:ℝ=>h) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using T.const_add g
  have B:= (fixedRapidity_cont_at (k:=k) C G).comp A
  have J:=actual_pChord_limit A B
  have T:=(actual_hole_momentum_g_jet g u).tendsto_slope_zero
  rw [←(actual_hole_momentum_g_jet g u).deriv] at T
  have E:=T.neg.div J D.ne'
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply E.congr'
  filter_upwards [A C,J.eventually_ne D.ne'] with h H V
  let a:=g+h
  let v:=fixedPhysicalRapidity k a
  have S:=actual_pChord a u v
  have Z:holeMomentum a v=k:=fixedRapidity_solves _ _ H
  rw [Z] at S
  change -(h⁻¹*(holeMomentum a u-holeMomentum g u))/pChord a u v=h⁻¹*(v-u)
  have V0:pChord a u v≠0:=V
  rw [P]
  apply (div_eq_iff V0).mpr
  linear_combination h⁻¹*S

#print axioms actual_momentum_chart_ball
#print axioms actual_fixedRapidity_coupling_jet
end AdS5CFT4.Perturbative.BES.Cusp
