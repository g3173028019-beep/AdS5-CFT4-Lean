import AdS5CFT4.Perturbative.QSCKonishiRootRay
import AdS5CFT4.Perturbative.QSCKonishiTrialQAsymptotic

/-! No selected actual Q_i can vanish identically on
the physical cut. The identity theorem in the
Zhukovsky root implies vanishing on the upper
imaginary ray, contradicting the independently
derived actual Q_i leading coefficient −1. This
removes a denominator nontriviality hypothesis in
the continuum gluing minimization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem trial_cut_nonzero {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c)(G:0<g)
    (D:4<d)(E:d<5)(i:Fin 4):∃t:ℝ,|t|<2*g ∧ trialCutQ T false t i≠0:=by
  by_contra! H
  have A:=raw_cutQ_zero_imaginary g d c T.mixed.Q T.mixed.upperHolomorphic G i H
  let h:=max 1 (max T.data.asymHeight T.mixed.asymHeight)+1
  let z:ℂ:=(h:ℂ)*I
  have H1:1<h:=by unfold h;linarith [le_max_left 1 (max T.data.asymHeight T.mixed.asymHeight)]
  have J2:T.data.asymHeight≤max T.data.asymHeight T.mixed.asymHeight:=le_max_left _ _
  have J3:T.mixed.asymHeight≤max T.data.asymHeight T.mixed.asymHeight:=le_max_right _ _
  have J4:max T.data.asymHeight T.mixed.asymHeight≤max 1 (max T.data.asymHeight T.mixed.asymHeight):=le_max_right _ _
  have H2:T.data.asymHeight<h:=by unfold h;linarith
  have H3:T.mixed.asymHeight<h:=by unfold h;linarith
  have Z:z.im=h:=by unfold z;simp [Complex.mul_im]
  have R:z.re=0:=by unfold z;simp [Complex.mul_re]
  have W:Above T.mixed.asymHeight (z+I/2):=by unfold Above;norm_num [Complex.add_im,Z];linarith
  have L:=actual_trialQ_leading T D E z (by rw [Z];exact H1) (show Above T.data.asymHeight z by unfold Above;rw [Z];exact H2) W i
  have C:∀n:ℕ,physicalTrialQ T (rising z n) i=0:=by
    intro n
    apply A
    · rw [rising_im,Z]
      have N:0≤(n:ℝ):=by positivity
      linarith
    · simp [rising,Complex.add_re,Complex.mul_re,R]
  have L0:Tendsto (fun _:ℕ=>(0:ℂ)) atTop (𝓝 (-1)):=by
    apply L.congr
    intro n
    rw [C n,zero_div]
  exact (by norm_num : (0:ℂ)≠ -1) (tendsto_nhds_unique tendsto_const_nhds L0)

#print axioms trial_cut_nonzero
end AdS5CFT4.Perturbative.QSC.MixedQ
