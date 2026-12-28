import AdS5CFT4.Perturbative.MirrorLargeLengthFull

/-! All higher mirror bound-state charges Q≥2 are exponentially
subleading to the literal Q=1 saddle at fixed finite g, provided
the actual dynamical transfer weights are summable in the specified
finite reference length 3. This is an honest sufficient condition
on a signed F-term, not an assumed complete TBA solution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Mirror
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def firstMirrorGap(g:ℝ)(Q:ℕ)(v:ℝ):ℝ:=mirrorEnergy g Q v-mirrorEnergy g 1 0
def mirrorChargeGap(g:ℝ):ℝ:=firstMirrorGap g 2 0
def mirrorRefTerm(A:ℕ→ℝ→ℝ)(g:ℝ)(Q:ℕ)(v:ℝ):ℝ:=|A Q v| *exp (-3*firstMirrorGap g Q v)
def mirrorRefNorm(A:ℕ→ℝ→ℝ)(g:ℝ)(Q:ℕ):ℝ:=∫v,mirrorRefTerm A g Q v
def mirrorScaledCharge(A:ℕ→ℝ→ℝ)(g:ℝ)(Q:ℕ)(R:ℝ):ℝ:=
  ∫v,A Q v*exp (-R^2*firstMirrorGap g Q v)

theorem mirrorChargeGap_pos{g:ℝ}(G:0<g):0<mirrorChargeGap g:=by
  unfold mirrorChargeGap firstMirrorGap
  exact sub_pos.mpr (mirrorEnergy_strict_radius G (Q:=1) (R:=2) (v:=0) (w:=0) (by norm_num))

theorem all_higher_gap{g:ℝ}(G:0<g){Q:ℕ}(N:2≤Q)(v:ℝ):
    mirrorChargeGap g≤firstMirrorGap g Q v:=by
  unfold mirrorChargeGap firstMirrorGap
  apply sub_le_sub_right
  apply mirrorEnergy_mono_radius G
  have N':(2:ℝ)≤Q:=by exact_mod_cast N
  have P:(2:ℝ)^2≤(Q:ℝ)^2:=pow_le_pow_left₀ (by norm_num) N' 2
  norm_num at P ⊢
  nlinarith [sq_nonneg v]

theorem actual_higher_charge_integral_bound{A:ℕ→ℝ→ℝ}{g:ℝ}(G:0<g){Q:ℕ}(N:2≤Q)
    (I:Integrable (mirrorRefTerm A g Q)){R:ℝ}(R0:2≤R):
    ‖mirrorScaledCharge A g Q R‖≤exp (-(R^2-3)*mirrorChargeGap g)*mirrorRefNorm A g Q:=by
  have H:∀ᵐ v:ℝ ∂volume,‖A Q v*exp (-R^2*firstMirrorGap g Q v)‖≤
    exp (-(R^2-3)*mirrorChargeGap g)*mirrorRefTerm A g Q v:=by
    apply ae_of_all
    intro v
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    unfold mirrorRefTerm
    calc
      _=exp (-(R^2-3)*firstMirrorGap g Q v)*(|A Q v| *exp (-3*firstMirrorGap g Q v)):=by
        rw [←mul_assoc,mul_comm (exp (-(R^2-3)*firstMirrorGap g Q v)),mul_assoc,←exp_add]
        congr 2
        ring
      _≤_:=mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_left (all_higher_gap G N v) (show 0≤R^2-3 by nlinarith)])) (by positivity)
  unfold mirrorScaledCharge mirrorRefNorm
  have T:=norm_integral_le_of_norm_le (I.const_mul (exp (-(R^2-3)*mirrorChargeGap g))) H
  rwa [integral_const_mul] at T

theorem actual_higher_tower_norm_bound{A:ℕ→ℝ→ℝ}{g:ℝ}(G:0<g)
    (I:∀q:ℕ,Integrable (mirrorRefTerm A g (q+2)))
    (S:Summable (fun q:ℕ=>mirrorRefNorm A g (q+2))){R:ℝ}(R0:2≤R):
    ‖∑'q:ℕ,mirrorScaledCharge A g (q+2) R‖≤
      exp (-(R^2-3)*mirrorChargeGap g)*(∑'q:ℕ,mirrorRefNorm A g (q+2)):=by
  have T:=S.mul_left (exp (-(R^2-3)*mirrorChargeGap g))
  have H(q:ℕ):‖mirrorScaledCharge A g (q+2) R‖≤
      exp (-(R^2-3)*mirrorChargeGap g)*mirrorRefNorm A g (q+2):=
    actual_higher_charge_integral_bound G (by omega) (I q) R0
  have J:Summable (fun q:ℕ=>‖mirrorScaledCharge A g (q+2) R‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) H T
  exact (norm_tsum_le_tsum_norm J).trans ((J.tsum_le_tsum H T).trans_eq (by rw [tsum_mul_left]))

theorem actual_higher_tower_negligible{A:ℕ→ℝ→ℝ}{g:ℝ}(G:0<g)
    (I:∀q:ℕ,Integrable (mirrorRefTerm A g (q+2)))
    (S:Summable (fun q:ℕ=>mirrorRefNorm A g (q+2))):
    Tendsto (fun R:ℝ=>R*(∑'q:ℕ,mirrorScaledCharge A g (q+2) R)) atTop (𝓝 0):=by
  let d:=mirrorChargeGap g
  let C:=∑'q:ℕ,mirrorRefNorm A g (q+2)
  have T:=(scaled_exp_tail d (mirrorChargeGap_pos G)).const_mul (exp (2*d)*C)
  rw [mul_zero] at T
  apply squeeze_zero_norm' _ T
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R R0
  rw [norm_mul,Real.norm_eq_abs R,abs_of_nonneg (by linarith)]
  calc
    _≤R*(exp (-(R^2-3)*d)*C):=
      mul_le_mul_of_nonneg_left (actual_higher_tower_norm_bound G I S R0) (by linarith)
    _=_:=by
      rw [show -(R^2-3)*d=2*d+ -(R^2-1)*d by ring,exp_add]
      ring

theorem actual_full_mirror_Fterm_saddle{A:ℕ→ℝ→ℝ}{g:ℝ}(G:0<g){C:ℝ}(C0:0≤C)
    (M:Measurable (A 1))(H:ContinuousAt (A 1) 0)(B:∀v,|A 1 v|≤C)
    (I:∀q:ℕ,Integrable (mirrorRefTerm A g (q+2)))
    (S:Summable (fun q:ℕ=>mirrorRefNorm A g (q+2))):
    Tendsto (fun R:ℝ=>R*(mirrorScaledCharge A g 1 R+(∑'q:ℕ,mirrorScaledCharge A g (q+2) R)))
      atTop (𝓝 (A 1 0*sqrt (π/gapCurvature g 1))):=by
  have T:=(actual_mirror_F_saddle M H G (by decide:0<1) C0 B).add (actual_higher_tower_negligible G I S)
  rw [add_zero] at T
  apply T.congr
  intro R
  unfold mirrorScaledCharge mirrorFMode firstMirrorGap mirrorGap
  ring

#print axioms actual_full_mirror_Fterm_saddle
end AdS5CFT4.Perturbative.MagnonRep.Mirror
