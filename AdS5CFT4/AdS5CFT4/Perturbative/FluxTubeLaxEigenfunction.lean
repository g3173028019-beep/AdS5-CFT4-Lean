import AdS5CFT4.Perturbative.FluxTubeLaxTransfer

/-! Actual two-site noncompact scalar numerator monodromy eigenvalue.
The source Gauss wave independently established in the collision
chain now solves the true Lax differential eigen-equation in
homogeneous coordinates. Extract also the original σ-plane-wave
frame and the physical two-site auxiliary normalization. This does
not establish the separate microscopic Hamiltonian commutation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Lax
open Complex Real Filter
open scoped Topology ENNReal
open AdS5CFT4.Perturbative.FluxTube.Collision
open AdS5CFT4.Perturbative.FluxTube.Heptagon

theorem actual_partial_eigen(wSpec:ℂ)(u v:ℝ){x y:ℂ}(X:x∈slitPlane)(Y:y∈slitPlane)
    (H:‖x/y‖ₑ<1):
    transfer (1/2) wSpec (raw (powerU u) (powerU v) (sourcePartial u v)) x y=
      (wSpec-(u:ℂ))*(wSpec-(v:ℂ))*raw (powerU u) (powerU v) (sourcePartial u v) x y:=by
  let a:=plus (u:ℂ)
  let b:=minus (v:ℂ)
  let p:=AdS5CFT4.SUSY.Blocks.gauss a b (a+b)
  have C:AdS5CFT4.SUSY.Blocks.Regular (a+b):=by
    intro n E
    have A:=realPlus_pos u
    have B:=realMinus_pos v
    have R:0<(a+b+(n:ℂ)).re:=by simp [a,b];linarith
    rw [E,Complex.zero_re] at R;exact (lt_irrefl _) R
  have rx:‖x/y‖ₑ<p.radius:=H.trans_le (AdS5CFT4.SUSY.Blocks.gauss_radius a b (a+b) C)
  have K0:∀ᶠ r in 𝓝 (x/y),‖r‖ₑ<p.radius:=
    (isOpen_lt continuous_eNorm continuous_const).mem_nhds rx
  have K:∀ᶠ r in 𝓝 (x/y),DifferentiableAt ℂ (sourcePartial u v) r:=K0.mono fun _ hz=>
    (AdS5CFT4.SUSY.Blocks.slope_deriv p hz).differentiableAt
  have F:DifferentiableAt ℂ (sourcePartial u v) (x/y):=K.self_of_nhds
  have G:DifferentiableAt ℂ (deriv (sourcePartial u v)) (x/y):=
    ((AdS5CFT4.SUSY.Blocks.slope_deriv (AdS5CFT4.SUSY.Blocks.slope p)
      (rx.trans_le (AdS5CFT4.SUSY.Blocks.slope_radius p))).congr_of_eventuallyEq
        (K0.mono fun _ hz=>(AdS5CFT4.SUSY.Blocks.slope_deriv p hz).deriv)).differentiableAt
  have E:gaussResidual u v (sourcePartial u v) (x/y)=0:=by
    have T:=source_partial_jet u v H
    dsimp only at T
    unfold gaussResidual
    unfold plus minus at T
    convert T using 1
    ring
  rw [actual_transfer_reduction wSpec u v (sourcePartial u v) X Y F G K]
  unfold raw
  simp only [E,mul_zero,add_zero];ring

theorem actual_coordinate_power(u σ:ℝ):
    (Real.exp (2*σ):ℂ)^powerU u=(Real.exp (-σ):ℂ)*wave (2*u) σ:=by
  have X:0<Real.exp (2*σ):=Real.exp_pos _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr X.ne'),←Complex.ofReal_log X.le,Real.log_exp,
    Complex.ofReal_exp]
  unfold powerU wave
  rw [←Complex.exp_add]
  congr 1;push_cast;ring

theorem actual_raw_frame(u v σ ρ:ℝ)(f:ℂ→ℂ):
    raw (powerU u) (powerU v) f (Real.exp (2*σ):ℂ) (Real.exp (2*ρ):ℂ)=
      (Real.exp (-(σ+ρ)):ℂ)*(wave (2*u) σ*wave (2*v) ρ*f (Real.exp (2*(σ-ρ)):ℂ)):=by
  unfold raw
  rw [actual_coordinate_power,actual_coordinate_power,
    ←Complex.ofReal_div,←Real.exp_sub,show 2*σ-2*ρ=2*(σ-ρ) by ring,
    show (Real.exp (-(σ+ρ)):ℂ)=(Real.exp (-σ):ℂ)*(Real.exp (-ρ):ℂ) by rw [neg_add,Real.exp_add];push_cast;rfl]
  ring

def normalizedTransfer(wSpec:ℝ)(f:FieldFn)(x y:ℂ):ℂ:=
    transfer (1/2) (wSpec:ℂ) f x y/((wSpec:ℂ)^2+1/4)

theorem actual_normalized_eigen(wSpec u v:ℝ){x y:ℂ}(X:x∈slitPlane)(Y:y∈slitPlane)
    (H:‖x/y‖ₑ<1):
    normalizedTransfer wSpec (raw (powerU u) (powerU v) (sourcePartial u v)) x y=
      (((wSpec:ℂ)-u)*((wSpec:ℂ)-v)/((wSpec:ℂ)^2+1/4))*
       raw (powerU u) (powerU v) (sourcePartial u v) x y:=by
  unfold normalizedTransfer
  rw [actual_partial_eigen wSpec u v X Y H];ring

#print axioms actual_partial_eigen
#print axioms actual_raw_frame
#print axioms actual_normalized_eigen
end AdS5CFT4.Perturbative.FluxTube.Lax
