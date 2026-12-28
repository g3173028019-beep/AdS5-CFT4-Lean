import AdS5CFT4.Localization.WilsonFiniteLengthMatch
import AdS5CFT4.Localization.WilsonBoundaryStrongDictionary
/-! Finite-length Wilson observables with a continuous angular prescription. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength
local notation "posZero" => 𝓝[>] (0:ℝ)

def classicalGap(e a:ℝ):ℝ:=4*(lScaled (matchE a e) 1-lScaled e a)

lemma matched_diff{a:ℝ}(A:1≤a):
    Tendsto (fun e=>lScaled e a-lScaled (matchE a e) 1) posZero (𝓝 0):=by
  have H:=(diff_limit A).sub ((diff_limit (a:=1) le_rfl).comp (match_limit A))
  rw [sub_self] at H
  apply H.congr'
  filter_upwards [match_spec A] with e E
  change lScaled e a-sHalf e a-(lScaled (matchE a e) 1-sHalf (matchE a e) 1)=_
  rw [E.2]
  ring

theorem classical_fixed_s{a:ℝ}(A:1≤a):
    Tendsto (fun e=>classicalGap e a*Real.exp (2*lScaled e a)) posZero
      (𝓝 (16/Real.exp 2*(1-Real.cos (thetaInfinity a)))):=by
  have D:=Real.continuous_exp.continuousAt.tendsto.comp ((matched_diff A).const_mul 2)
  simp only [mul_zero,Real.exp_zero] at D
  have B:=((correction (a:=1) le_rfl).comp (match_limit A)).mul D
  have H:=B.sub (correction A)
  have E:(16*Real.exp (-2)/(2*1-1))*1-16*Real.exp (-2)/(2*a-1)=16/Real.exp 2*(1-Real.cos (thetaInfinity a)):=by
    rw [cos_angle A,Real.exp_neg]
    norm_num
    ring
  rw [E] at H
  apply H.congr'
  filter_upwards [match_spec A] with e Z
  change (4*(lScaled (matchE a e) 1-sHalf (matchE a e) 1+1)*Real.exp (2*lScaled (matchE a e) 1))*
      Real.exp (2*(lScaled e a-lScaled (matchE a e) 1))-
      4*(lScaled e a-sHalf e a+1)*Real.exp (2*lScaled e a)=_
  rw [mul_assoc,←Real.exp_add,show 2*lScaled (matchE a e) 1+2*(lScaled e a-lScaled (matchE a e) 1)=2*lScaled e a by ring,Z.2]
  unfold classicalGap
  ring

namespace Mirror
open AdS5CFT4.Localization.BoundaryDressing

def singleExtended(g:ℝ)(L:ℕ)(φ θ:ℝ):ℝ:=
  (Real.cos φ-Real.cos θ)*signedF g 1/BoundaryDressing.rad g*prop g^(L+1)

lemma single_agrees{φ:ℝ}(P:0<φ)(Q:φ<π)(g:ℝ)(L:ℕ)(θ:ℝ):
    chargeEnergy g 1 L φ θ=singleExtended g L φ θ:=charge_one_read P Q g L θ
lemma single_continuous(g:ℝ)(L:ℕ)(θ:ℝ):Continuous (fun φ=>singleExtended g L φ θ):=by
  unfold singleExtended
  exact (((Real.continuous_cos.sub continuous_const).mul continuous_const).div_const _).mul continuous_const

theorem mirror_zero_angle(θ:ℝ)(L:ℝ→ℕ)
    (H:Tendsto (fun g:ℝ=>(L g:ℝ)/g^3) atTop (𝓝 0)):
    Tendsto (fun g:ℝ=>singleExtended g (L g) 0 θ*Real.exp ((L g:ℝ)/(2*g))/g) atTop
      (𝓝 (16/Real.exp 2*(1-Real.cos θ))):=by
  have U:=true_propagation 1 Nat.one_pos L H
  simp only [Nat.cast_one,div_one,one_mul] at U
  have T:=((first_charge_dressing.mul rad_ratio).mul U).const_mul (1-Real.cos θ)
  rw [show (1-Real.cos θ)*(64/Real.exp 2*(1/4)*1)=16/Real.exp 2*(1-Real.cos θ) by ring] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  unfold singleExtended
  rw [Real.cos_zero]
  field_simp [G.ne']
  <;>ring

theorem selected_dictionary{a:ℝ}(A:1≤a)(L:ℝ→ℕ)
    (H:Tendsto (fun g:ℝ=>(L g:ℝ)/g^3) atTop (𝓝 0)):
    ∃c:ℝ,Tendsto (fun e=>classicalGap e a*Real.exp (2*lScaled e a)) posZero (𝓝 c) ∧
      Tendsto (fun g:ℝ=>singleExtended g (L g) 0 (thetaInfinity a)*Real.exp ((L g:ℝ)/(2*g))/g) atTop (𝓝 c):=
  ⟨_,classical_fixed_s A,mirror_zero_angle (thetaInfinity a) L H⟩

#print axioms classical_fixed_s
#print axioms selected_dictionary
end Mirror
end AdS5CFT4.Localization.WilsonFiniteLength
