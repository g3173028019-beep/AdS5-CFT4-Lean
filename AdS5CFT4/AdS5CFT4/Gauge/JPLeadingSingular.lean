import AdS5CFT4.Gauge.JPLeadingInvariant
/-! Divergence test for the leading curvature invariant. -/
noncomputable section
namespace AdS5CFT4.Gauge.JP
open Real Filter Set
open scoped Topology
theorem transverse_residue_zero {s:ℝ}(sp:0<s)(s4:s<4)(h:w s 2=2):s=4/3:=by
  have D:=delta_pos s
  have E:=delta_square s
  unfold w b at h
  norm_num at h
  have V:2-s=2*delta s:=(div_eq_iff D.ne').mp h
  have F:(2-s)^2=4*delta s^2:=by rw [V];ring
  rw [E] at F
  have G:(s-4/3)*(s-4)=0:=by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp G).resolve_right (sub_ne_zero.mpr s4.ne))
theorem transverse_residue(s:ℝ):
    Tendsto (fun x=>(1-x)*H s x 2) (𝓝[<] (1:ℝ)) (𝓝 ((w s 2-2)/2)):=by
  have C:ContinuousAt (fun x:ℝ=>(-1-x^2+w s 2*x)/(1+x)) 1:=by fun_prop (disch:=norm_num)
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have E:(-1-(1:ℝ)^2+w s 2*1)/(1+1)=(w s 2-2)/2:=by norm_num;ring
  rw [E] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x hx
  unfold H
  field_simp [show 1-x^2≠0 by nlinarith [hx.1,hx.2],show 1+x≠0 by linarith [hx.1]]
  <;>ring
theorem physical_diverges {s:ℝ}(sp:0<s)(s4:s<4)(sn:s≠4/3):
    Tendsto (physicalInvariant s) (𝓝[<] (1:ℝ)) atTop:=by
  have N:w s 2-2≠0:=sub_ne_zero.mpr (fun H=>sn (transverse_residue_zero sp s4 H))
  let C:=((w s 2-2)/2)^4
  have Cp:0<C:=by
    dsimp [C]
    have P:=sq_pos_of_ne_zero (div_ne_zero N (by norm_num:(2:ℝ)≠0))
    convert sq_pos_of_ne_zero P.ne' using 1 <;>ring
  have L:=((transverse_residue s).pow 4).const_mul 2
  have P:∀ᶠ x:ℝ in 𝓝[<] 1,C<2*((1-x)*H s x 2)^4:=L.eventually (Ioi_mem_nhds (by change C<2*C;linarith))
  apply tendsto_atTop.2
  intro M
  have D:ContinuousAt (fun x:ℝ=>(1-x)^4*M) 1:=by fun_prop
  have R:Tendsto (fun x:ℝ=>(1-x)^4*M) (𝓝[<] 1) (𝓝 0):=by
    simpa using D.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num),P,R.eventually (Iio_mem_nhds Cp)] with x hx HP HM
  have A:=mul_le_mul_of_nonneg_left (transverse_lower (s:=s) hx.1 hx.2) (pow_nonneg (sub_nonneg.mpr hx.2.le) 4)
  rw [mul_pow] at HP
  have X:0<(1-x)^4:=pow_pos (sub_pos.mpr hx.2) _
  apply (mul_le_mul_iff_right₀ X).mp
  nlinarith
#print axioms physical_diverges
end AdS5CFT4.Gauge.JP
