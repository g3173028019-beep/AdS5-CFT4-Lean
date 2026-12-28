import AdS5CFT4.Moduli.D3EllipsoidFiveAxisGradient
/-! Actual original ten-dimensional worldvolume spatial
orthonormal sectional curvature on the five-axis confocal
spectator ray. A finite IIB source locus cannot be regular
on this exterior approach: the measured curvature diverges. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Set Filter
open scoped Topology

def spectatorSection(L:ℝ)(a:R6)(j:Fin 6)(r:ℝ):ℝ:=
    Warp.orthParallelSection (warpA L a) (nearObserver j r)

theorem actual_spectator_section {L:ℝ}{a:R6}{j:Fin 6}(az:a j=0)(ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r):
    spectatorSection L a j r= -exp (-2*warpA L a (nearObserver j r))*
      Warp.norm2 (dA a (nearObserver j r)):=by
  have ex:Exterior a (nearObserver j r):=⟨r^2,sq_pos_of_pos rp,near_axis_confocal az rp⟩
  exact Warp.parallel_orth_section (actual_A_jet (L:=L) (five_axes_nonnegative az ap) ex)

theorem exact_Hsqrt (L:ℝ)(a:R6)(y:D3Transverse):
    sqrt (Hcart L a y)=exp (2*warpA L a y):=by
  apply (sqrt_eq_iff_eq_sq (Hcart_pos L a y).le (exp_pos _).le).mpr
  unfold Hcart warpA
  rw [←exp_nat_mul]
  congr 1
  norm_num <;>ring

theorem exact_section_exp_factor {L:ℝ}(lp:0<L){a:R6}{j:Fin 6}(az:a j=0)
    (ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r):
    sqrt r*exp (-2*warpA L a (nearObserver j r))=sqrt (sqrt (nearProduct a j r))/L^2:=by
  rw [show -2*warpA L a (nearObserver j r)= -(2*warpA L a (nearObserver j r)) by ring,
    exp_neg,←exact_Hsqrt,actual_five_axis_near lp az ap rp,
    sqrt_div' _ (sqrt_nonneg _),sqrt_mul (pow_nonneg lp.le _),
    show sqrt (L^4)=L^2 by rw [show L^4=(L^2)^2 by ring,sqrt_sq (sq_nonneg _)]]
  field_simp [lp.ne',(sqrt_pos.mpr rp).ne',(sqrt_pos.mpr (sqrt_pos.mpr (nearProduct_pos ap r))).ne']
  <;>ring

def scaledSection(L:ℝ)(a:R6)(j:Fin 6)(r:ℝ):ℝ:=r^2*sqrt r*spectatorSection L a j r

theorem actual_scaled_curvature {L:ℝ}(lp:0<L){a:R6}{j:Fin 6}(az:a j=0)
    (ap:∀i,i≠j→0<a i){r:ℝ}(rp:0<r):
    scaledSection L a j r= -(sqrt (sqrt (nearProduct a j r))/L^2)*
      (r^2*Warp.norm2 (dA a (nearObserver j r))) :=by
  unfold scaledSection
  rw [actual_spectator_section az ap rp,show r^2*sqrt r*(-exp (-2*warpA L a (nearObserver j r))*
      Warp.norm2 (dA a (nearObserver j r)))= -(sqrt r*exp (-2*warpA L a (nearObserver j r)))*
      (r^2*Warp.norm2 (dA a (nearObserver j r))) by ring,
    exact_section_exp_factor lp az ap rp]

def curvatureCoefficient(L:ℝ)(a:R6)(j:Fin 6):ℝ:=sqrt (sqrt (nearProduct a j 0))/(16*L^2)

theorem curvatureCoefficient_pos {L:ℝ}(lp:0<L){a:R6}{j:Fin 6}(ap:∀i,i≠j→0<a i):
    0 < curvatureCoefficient L a j:=by
  unfold curvatureCoefficient
  exact div_pos (sqrt_pos.mpr (sqrt_pos.mpr (nearProduct_pos ap _))) (by positivity)

theorem actual_scaled_curvature_limit {L:ℝ}(lp:0<L){a:R6}{j:Fin 6}(az:a j=0)
    (ap:∀i,i≠j→0<a i):
    Tendsto (scaledSection L a j) (𝓝[>] 0) (𝓝 (-curvatureCoefficient L a j)):=by
  have C:Continuous (fun r:ℝ=> -(sqrt (sqrt (nearProduct a j r))/L^2)):=by
    have H:Continuous (nearProduct a j):=by unfold nearProduct;fun_prop
    fun_prop
  have H:=((C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).mul
    (actual_near_grad_scaled_limit az ap)
  have T:-(sqrt (sqrt (nearProduct a j 0))/L^2)*(1/16)= -curvatureCoefficient L a j:=by
    unfold curvatureCoefficient;ring
  change Tendsto _ _ (𝓝 (-(sqrt (sqrt (nearProduct a j 0))/L^2)*(1/16))) at H
  rw [T] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
  exact (actual_scaled_curvature lp az ap hr).symm

theorem actual_curvature_diverges {L:ℝ}(lp:0<L){a:R6}{j:Fin 6}(az:a j=0)
    (ap:∀i,i≠j→0<a i):
    Tendsto (spectatorSection L a j) (𝓝[>] 0) atBot:=by
  apply tendsto_atBot.mpr
  intro b
  let c:=curvatureCoefficient L a j
  have cp:0<c:=curvatureCoefficient_pos lp ap
  have h:∀ᶠ r in 𝓝[>] (0:ℝ),scaledSection L a j r< -c/2:=
    (actual_scaled_curvature_limit lp az ap).eventually (gt_mem_nhds (by linarith : -c< -c/2))
  have D:Continuous (fun r:ℝ=>r^2*sqrt r):=by fun_prop
  have t:Tendsto (fun r:ℝ=>r^2*sqrt r) (𝓝[>] 0) (𝓝 0):=by
    simpa using (D.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have hp:0<c/(2*(|b|+1)):=by positivity
  have small:∀ᶠ r in 𝓝[>] (0:ℝ),r^2*sqrt r<c/(2*(|b|+1)):=t.eventually (gt_mem_nhds hp)
  filter_upwards [h,small,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hh hs hr
  have rp:0<r:=hr
  have sp:0<r^2*sqrt r:=by positivity
  by_contra H
  have J:b≤spectatorSection L a j r:=le_of_lt (lt_of_not_ge H)
  have K:=mul_le_mul_of_nonneg_left J sp.le
  unfold scaledSection at hh
  have A:=mul_le_mul_of_nonneg_left (neg_abs_le b) sp.le
  have B:(r^2*sqrt r)*(2*(|b|+1))<c:=(lt_div_iff₀ (by positivity : 0<2*(|b|+1))).mp hs
  nlinarith

#print axioms actual_spectator_section
#print axioms actual_scaled_curvature_limit
#print axioms actual_curvature_diverges
end AdS5CFT4.Moduli.Ellipsoid
