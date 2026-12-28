import AdS5CFT4.Localization.WilsonBoundaryMirrorDenom
/-! Actual mirror dressing ratio (69) of 1203.1913 and the double
pole stripped by the precisely measured integer sinh zero. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

def mirrorRatio(g:ℝ)(a:ℕ)(u:ℝ):ℂ:=
  F g (mirrorPlus g a u)*F g (mirrorMinus g a u)⁻¹/
    (F g (mirrorMinus g a u)*F g (mirrorPlus g a u)⁻¹)
def mirrorNumer(g:ℝ)(a:ℕ)(u:ℝ):ℂ:=
  Complex.exp (2*(P g (mirrorPlus g a u)-P g (mirrorMinus g a u)))
def residueU(g:ℝ)(a:ℕ):ℂ:=((a:ℂ)^2/4)*Complex.exp (4*P g (mirrorPlus g a 0)+2*mean g)

lemma inv_exterior{x:ℂ}(X:‖x‖<1)(N:x≠0):1<‖x⁻¹‖:=by
  rw [norm_inv]
  exact one_lt_inv₀ (norm_pos_iff.mpr N) |>.mpr X

lemma four_ratio(g:ℝ){p m:ℂ}(Pp:1<‖p‖)(Mm:‖m‖<1)(Mn:m≠0)
    (N:S g p*S g m≠0):
    F g p*F g m⁻¹/(F g m*F g p⁻¹)=
      Complex.exp (2*(P g p-P g m))/(S g p*S g m):=by
  have Pn:p≠0:=by intro E;rw [E,norm_zero] at Pp;linarith
  have HP:P g p⁻¹= -mean g-P g p:=by linear_combination inversion g Pn Pp.ne'
  have HM:P g m⁻¹= -mean g-P g m:=by linear_combination inversion g Mn Mm.ne
  rw [exterior g Pp,exterior g (inv_exterior Mm Mn),interior g Mm,interior g (inv_interior Pp),S_inv,
    HP,HM]
  rw [show Complex.exp (P g m)*S g m*(Complex.exp (-mean g-P g p)*S g p)=
      (Complex.exp (P g m)*Complex.exp (-mean g-P g p))*(S g p*S g m) by ring,
    ←Complex.exp_add,←Complex.exp_add,div_mul_eq_div_div,←Complex.exp_sub]
  congr 2
  ring

theorem mirror_ratio {g:ℝ}(G:0<g)(a:ℕ)(A:0<a):
    ∀ᶠ u in 𝓝[≠] (0:ℝ),mirrorRatio g a u=mirrorNumer g a u/(denom a u:ℂ):=by
  have R:=(sheets G (by exact_mod_cast A:0<(a:ℝ))).filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))
  filter_upwards [R,measured_denom G a A,self_mem_nhdsWithin] with u U D V
  have N:denom a u≠0:=(denom_pos a (show u≠0 from V)).ne'
  have Z:mirrorMinus g a u≠0:=by
    unfold mirrorMinus
    apply inv_ne_zero
    rw [map_ne_zero]
    intro X
    have W:=U.1
    rw [X,norm_zero] at W
    norm_num at W
  unfold mirrorRatio mirrorNumer
  rw [four_ratio g U.1 U.2.1 Z (by rw [D];exact Complex.ofReal_ne_zero.mpr N),D]

lemma numerator_limit {g:ℝ}(G:0<g)(a:ℕ)(A:0<a):
    Tendsto (mirrorNumer g a) (𝓝 0) (𝓝 (Complex.exp (4*P g (mirrorPlus g a 0)+2*mean g))) :=by
  have A':0<(a:ℝ):=by exact_mod_cast A
  have C:ContinuousAt (mirrorNumer g a) 0:=by
    unfold mirrorNumer
    exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul ((P_plus_cont G A').sub (P_minus_cont G A')))
  have H:mirrorNumer g a 0=Complex.exp (4*P g (mirrorPlus g a 0)+2*mean g):=by
    unfold mirrorNumer
    rw [P_zero_relation G A']
    congr 1
    ring
  rw [←H]
  exact C.tendsto

lemma scaled_denom(a:ℕ){u:ℝ}(U:u≠0):
    u^2/denom a u=((2*π*u)^2+(π*a)^2)/(4*π^2*(BoundaryFlavor.sinhc (2*π*u))^2):=by
  have P:2*π*u≠0:=mul_ne_zero (by positivity:0<2*π).ne' U
  have H:=BoundaryFlavor.sinhc_mul (2*π*u)
  unfold denom
  rw [←H]
  have Z:BoundaryFlavor.sinhc (2*π*u)≠0:=(BoundaryFlavor.sinhc_pos _).ne'
  field_simp [Real.pi_ne_zero,U,Z]
  <;> ring

lemma scaled_denom_limit(a:ℕ):Tendsto (fun u:ℝ=>u^2/denom a u) (𝓝[≠] 0) (𝓝 ((a:ℝ)^2/4)):=by
  have C:Continuous (fun u:ℝ=>((2*π*u)^2+(π*a)^2)/(4*π^2*(BoundaryFlavor.sinhc (2*π*u))^2)):=by
    apply (by fun_prop : Continuous (fun u:ℝ=>(2*π*u)^2+(π*a)^2)).div
    · exact continuous_const.mul ((sinhc_cont.comp (continuous_const.mul continuous_id)).pow 2)
    · intro u;positivity [BoundaryFlavor.sinhc_pos (2*π*u)]
  have V:((2*π*(0:ℝ))^2+(π*a)^2)/(4*π^2*(BoundaryFlavor.sinhc (2*π*0))^2)=(a:ℝ)^2/4:=by
    simp [BoundaryFlavor.sinhc_zero]
    field_simp [Real.pi_ne_zero]
  have H:=C.continuousAt.tendsto (x:=0)
  rw [V] at H
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  exact (scaled_denom a (show u≠0 from U)).symm

theorem double_pole_u {g:ℝ}(G:0<g)(a:ℕ)(A:0<a):
    Tendsto (fun u:ℝ=>(u:ℂ)^2*mirrorRatio g a u) (𝓝[≠] 0) (𝓝 (residueU g a)):=by
  have T: Tendsto (fun u:ℝ=>((u^2/denom a u:ℝ):ℂ)) (𝓝[≠] 0) (𝓝 (((a:ℝ)^2/4:ℝ):ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (scaled_denom_limit a)
  have H:=T.mul ((numerator_limit G a A).mono_left nhdsWithin_le_nhds)
  have R:(((a:ℝ)^2/4:ℝ):ℂ)*Complex.exp (4*P g (mirrorPlus g a 0)+2*mean g)=residueU g a:=by unfold residueU;push_cast;rfl
  rw [R] at H
  apply H.congr'
  filter_upwards [mirror_ratio G a A] with u U
  rw [U]
  push_cast
  ring

#print axioms double_pole_u
end AdS5CFT4.Localization.BoundaryDressing
