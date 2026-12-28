import Mathlib
/-! Fixed-Cartan Higgs-sector gauge quantum mechanics of the
round T[SU(2)] wall; source Dedushenko–Pufu–Yacoby 1610.00740
Eq.(6.2–6.5). The localization to this 1d Gaussian is a physical
input. Check the actual first-order Green branches, jump,
anti-periodic seam, uniqueness of the branch constants, and
ordered contraction. Mass can be included in the argument σ. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WallHiggs
def h(σ:ℝ):ℝ:=(2*cosh (π*σ))⁻¹
def coeffP(ℓ σ:ℝ):ℝ:=(1+tanh (π*σ))/(2*ℓ)
def coeffM(ℓ σ:ℝ):ℝ:=(-1+tanh (π*σ))/(2*ℓ)
def plus(ℓ σ φ:ℝ):ℝ:=coeffP ℓ σ*exp (-σ*φ)
def minus(ℓ σ φ:ℝ):ℝ:=coeffM ℓ σ*exp (-σ*φ)
def green(ℓ σ φ:ℝ):ℝ:=if 0<φ then plus ℓ σ φ else
  if φ<0 then minus ℓ σ φ else tanh (π*σ)/(2*ℓ)
theorem h_pos(σ:ℝ):0<h σ:=by unfold h;positivity
theorem h_le(σ:ℝ):h σ≤1:=by unfold h;apply inv_le_one_of_one_le₀;linarith [one_le_cosh (π*σ)]

theorem plusD(ℓ σ φ:ℝ):HasDerivAt (plus ℓ σ) (-σ*plus ℓ σ φ) φ:=by
  unfold plus
  convert (((hasDerivAt_id' φ).const_mul (-σ)).exp.const_mul (coeffP ℓ σ)) using 1
  ring
theorem minusD(ℓ σ φ:ℝ):HasDerivAt (minus ℓ σ) (-σ*minus ℓ σ φ) φ:=by
  unfold minus
  convert (((hasDerivAt_id' φ).const_mul (-σ)).exp.const_mul (coeffM ℓ σ)) using 1
  ring
theorem greenD(ℓ σ:ℝ){φ:ℝ}(P:φ≠0):HasDerivAt (green ℓ σ) (-σ*green ℓ σ φ) φ:=by
  rcases lt_or_gt_of_ne P with H|H
  · have E:green ℓ σ=ᶠ[𝓝 φ]minus ℓ σ:=by
      filter_upwards [Iio_mem_nhds H] with x X
      change x<0 at X
      simp [green,X,not_lt.mpr X.le]
    rw [E.self_of_nhds]
    exact (minusD ℓ σ φ).congr_of_eventuallyEq E
  · have E:green ℓ σ=ᶠ[𝓝 φ]plus ℓ σ:=by
      filter_upwards [Ioi_mem_nhds H] with x X
      change 0<x at X
      simp [green,X]
    rw [E.self_of_nhds]
    exact (plusD ℓ σ φ).congr_of_eventuallyEq E

theorem plusLim(ℓ σ:ℝ):Tendsto (green ℓ σ) (𝓝[>] 0) (𝓝 (coeffP ℓ σ)):=by
  have H:Continuous (plus ℓ σ):=by unfold plus;fun_prop
  have T:Tendsto (plus ℓ σ) (𝓝[>] 0) (𝓝 (coeffP ℓ σ)):=by
    simpa [plus] using (H.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with φ P
  change 0<φ at P
  simp [green,P]
theorem minusLim(ℓ σ:ℝ):Tendsto (green ℓ σ) (𝓝[<] 0) (𝓝 (coeffM ℓ σ)):=by
  have H:Continuous (minus ℓ σ):=by unfold minus;fun_prop
  have T:Tendsto (minus ℓ σ) (𝓝[<] 0) (𝓝 (coeffM ℓ σ)):=by
    simpa [minus] using (H.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (0:ℝ)))
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with φ P
  change φ<0 at P
  simp [green,P,not_lt.mpr P.le]
theorem jump{ℓ:ℝ}(L:0<ℓ)(σ:ℝ):coeffP ℓ σ-coeffM ℓ σ=ℓ⁻¹:=by
  unfold coeffP coeffM
  field_simp [L.ne']
  <;>ring
theorem coincident(ℓ σ:ℝ):green ℓ σ 0=(coeffP ℓ σ+coeffM ℓ σ)/2:=by
  simp [green,coeffP,coeffM]
  ring

theorem seam_identity(x:ℝ):(1+tanh x)*exp (-x)= (1-tanh x)*exp x:=by
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos x).ne']
  rw [cosh_eq,sinh_eq,exp_neg]
  field_simp [(exp_pos x).ne']
  <;>ring
theorem seam{ℓ:ℝ}(L:0<ℓ)(σ:ℝ):
    green ℓ σ π= -green ℓ σ (-π):=by
  rw [green,if_pos pi_pos,green,if_neg (not_lt.mpr (neg_nonpos.mpr pi_pos.le)),if_pos (neg_neg_of_pos pi_pos)]
  unfold plus minus coeffP coeffM
  rw [show -σ*π=-(π*σ) by ring,show -σ*(-π)=π*σ by ring]
  have H:=seam_identity (π*σ)
  field_simp [L.ne']
  linear_combination H

theorem contraction_square{ℓ:ℝ}(L:0<ℓ)(σ:ℝ):
    coeffP ℓ σ*coeffM ℓ σ= -(h σ)^2/ℓ^2:=by
  unfold coeffP coeffM h
  rw [tanh_eq_sinh_div_cosh]
  field_simp [L.ne',(cosh_pos (π*σ)).ne']
  nlinarith [cosh_sq_sub_sinh_sq (π*σ)]
theorem ordered_pair{ℓ:ℝ}(L:0<ℓ)(σ:ℝ){φ:ℝ}(P:φ≠0):
    green ℓ σ φ*green ℓ σ (-φ)= -(h σ)^2/ℓ^2:=by
  have E(d:ℝ)(D:0<d):green ℓ σ d*green ℓ σ (-d)= -(h σ)^2/ℓ^2:=by
    rw [green,if_pos D,green,if_neg (not_lt.mpr (neg_nonpos.mpr D.le)),if_pos (neg_neg_of_pos D)]
    unfold plus minus
    rw [show coeffP ℓ σ*exp (-σ*d)*(coeffM ℓ σ*exp (-σ*(-d)))=
        (coeffP ℓ σ*coeffM ℓ σ)*(exp (-σ*d)*exp (-σ*(-d))) by ring,
      ←exp_add,show -σ*d + -σ*(-d)=0 by ring,exp_zero,mul_one,contraction_square L]
  rcases lt_or_gt_of_ne P with H|H
  · simpa [mul_comm,neg_neg] using E (-φ) (neg_pos.mpr H)
  · exact E φ H

#print axioms greenD
#print axioms seam
#print axioms ordered_pair
end AdS5CFT4.Localization.WallHiggs
