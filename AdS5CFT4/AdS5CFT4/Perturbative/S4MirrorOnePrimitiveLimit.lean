import AdS5CFT4.Perturbative.S4MirrorOnePrimitive
/-! # Genuine limits of the elementary antiderivative
Rational terms and the paired logarithm vanish at either real infinity.
Only the arctangents contribute, with their actual analytic endpoint
limits. No principal-value splitting into nonintegrable odd pieces. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Real Filter MeasureTheory
open scoped Topology

theorem rational_primitive_zero {l:Filter ℝ}
    (H:Tendsto (fun x:ℝ=>x⁻¹) l (𝓝 0))(N:∀ᶠ x:ℝ in l,x≠0)(k:ℕ):
    Tendsto (fun x:ℝ=>x/(1+x^2)^(k+1)) l (𝓝 0):=by
  have C:ContinuousAt (fun y:ℝ=>y^(2*k+1)/(1+y^2)^(k+1)) 0:=by
    have A:Continuous (fun y:ℝ=>y^(2*k+1)):=continuous_id.pow _
    have B:Continuous (fun y:ℝ=>(1+y^2)^(k+1)):=(continuous_const.add (continuous_id.pow 2)).pow _
    exact A.continuousAt.div B.continuousAt (by norm_num)
  have E:=C.tendsto.comp H
  simp only [zero_pow (by omega:2*k+1≠0),zero_pow (by decide:2≠0),add_zero,one_pow,zero_div] at E
  refine E.congr' (N.mono fun x hx=>?_ )
  change (x⁻¹)^(2*k+1)/(1+(x⁻¹)^2)^(k+1)=x/(1+x^2)^(k+1)
  have X:x^2≠0:=pow_ne_zero _ hx
  have U:1+x^2≠0:=by positivity
  rw [show 1+(x⁻¹)^2=(1+x^2)/x^2 by field_simp [hx] <;>ring,div_pow,inv_pow]
  rw [←pow_mul]
  have P:x^(2*k+1)≠0:=pow_ne_zero _ hx
  rw [show 2*(k+1)=2*k+1+1 by omega,pow_succ]
  field_simp [P,U,hx] <;>ring

theorem log_pair_zero {l:Filter ℝ}
    (H:Tendsto (fun x:ℝ=>x⁻¹) l (𝓝 0))(N:∀ᶠ x:ℝ in l,x≠0)(a:ℝ):
    Tendsto (fun x:ℝ=>log ((x-a)^2+4)-log ((x+a)^2+4)) l (𝓝 0):=by
  have C:ContinuousAt (fun y:ℝ=>((1-a*y)^2+4*y^2)/((1+a*y)^2+4*y^2)) 0:=by
    have A:Continuous (fun y:ℝ=>(1-a*y)^2+4*y^2):=by fun_prop
    have B:Continuous (fun y:ℝ=>(1+a*y)^2+4*y^2):=by fun_prop
    exact A.continuousAt.div B.continuousAt (by norm_num)
  have C1:ContinuousAt (fun y:ℝ=>log ((((1-a*y)^2+4*y^2)/((1+a*y)^2+4*y^2)))) 0:=by
    apply C.log
    norm_num
  have E:=C1.tendsto.comp H
  norm_num at E
  refine E.congr' (N.mono fun x hx=>?_ )
  change log (((1-a*x⁻¹)^2+4*(x⁻¹)^2)/((1+a*x⁻¹)^2+4*(x⁻¹)^2))=
    log ((x-a)^2+4)-log ((x+a)^2+4)
  have P:(x-a)^2+4≠0:=by positivity
  have M:(x+a)^2+4≠0:=by positivity
  rw [←Real.log_div P M]
  congr 1
  rw [show (1-a*x⁻¹)^2+4*(x⁻¹)^2=((x-a)^2+4)/x^2 by field_simp [hx] <;>ring,
      show (1+a*x⁻¹)^2+4*(x⁻¹)^2=((x+a)^2+4)/x^2 by field_simp [hx] <;>ring]
  field_simp [hx,M] <;>ring

theorem central_limit {l:Filter ℝ}{b:ℝ}
    (H:Tendsto (fun x:ℝ=>x⁻¹) l (𝓝 0))(N:∀ᶠ x:ℝ in l,x≠0)
    (A:Tendsto arctan l (𝓝 b)):
    Tendsto centralPrimitive l (𝓝 (104560/194481*b)):=by
  unfold centralPrimitive
  simpa using (((A.const_mul (104560/194481)).add
    ((rational_primitive_zero H N 0).const_mul (11195/18522))).add
    ((rational_primitive_zero H N 1).const_mul (40/147))).add
    ((rational_primitive_zero H N 2).const_mul (32/63))

theorem pair_limit {l:Filter ℝ}{b:ℝ}
    (H:Tendsto (fun x:ℝ=>x⁻¹) l (𝓝 0))(N:∀ᶠ x:ℝ in l,x≠0)
    {a:ℝ}(A:Tendsto (fun x:ℝ=>arctan ((x-a)/2)) l (𝓝 b))
    (B:Tendsto (fun x:ℝ=>arctan ((x+a)/2)) l (𝓝 b)):
    Tendsto (pairPrimitive a) l (𝓝 (shiftD (a^2)*b)):=by
  unfold pairPrimitive
  convert ((log_pair_zero H N a).const_mul (shiftC a/2)).add
    ((A.add B).const_mul (shiftD (a^2)/2)) using 1
  · ring

theorem shift_atTop(a:ℝ):Tendsto (fun x:ℝ=>x+a) atTop atTop:=
  tendsto_atTop_add_const_right _ a tendsto_id
theorem shift_atBot(a:ℝ):Tendsto (fun x:ℝ=>x+a) atBot atBot:=
  tendsto_atBot_add_const_right _ a tendsto_id

theorem pair_top(a:ℝ):Tendsto (pairPrimitive a) atTop (𝓝 (shiftD (a^2)*(π/2))):=by
  have A:=tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  apply pair_limit tendsto_inv_atTop_zero (eventually_ne_atTop 0)
  · simpa [Function.comp_def,sub_eq_add_neg] using A.comp ((shift_atTop (-a)).atTop_div_const (by norm_num:0<(2:ℝ)))
  · simpa [Function.comp_def] using A.comp ((shift_atTop a).atTop_div_const (by norm_num:0<(2:ℝ)))

theorem pair_bot(a:ℝ):Tendsto (pairPrimitive a) atBot (𝓝 (shiftD (a^2)*(-(π/2)))):=by
  have A:=tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot
  apply pair_limit tendsto_inv_atBot_zero (eventually_ne_atBot 0)
  · simpa [Function.comp_def,sub_eq_add_neg] using A.comp ((shift_atBot (-a)).atBot_div_const (by norm_num:0<(2:ℝ)))
  · simpa [Function.comp_def] using A.comp ((shift_atBot a).atBot_div_const (by norm_num:0<(2:ℝ)))

theorem shiftD_sum:shiftD rootU+shiftD rootV=52186975/2615380488:=by
  let u:=rootU
  let v:=rootV
  have P:u+4≠0:=by dsimp [u];linarith [U_pos]
  have M:v+4≠0:=by dsimp [v];linarith [V_pos]
  have E:shiftD u+shiftD v=(2*(506278075/6974347968)-63093125/2989006272*(u+v))/4+
    ((143761945/2324782656)*(u+v+8)-(6320525/332111808)*(2*(u*v)+4*(u+v)))/
    (4*(u*v+4*(u+v)+16)):=by
      unfold shiftD coeffA coeffB
      have J:u*v+4*(u+v)+16=(u+4)*(v+4):=by ring
      rw [J]
      field_simp [P,M] <;>ring
  dsimp only [u,v] at E
  rw [E,UV_sum,UV_prod]
  norm_num

def oneMass:ℝ:=486103285/871793496
theorem one_top:Tendsto onePrimitive atTop (𝓝 (oneMass*π/2)):=by
  have E:=central_limit tendsto_inv_atTop_zero (eventually_ne_atTop 0)
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop)
  unfold onePrimitive
  convert (E.add (pair_top (2*aHi))).add (pair_top (2*aLo)) using 1
  rw [rootU_eq,rootV_eq]
  unfold oneMass
  congr 1
  linear_combination -(Real.pi/2)*shiftD_sum

theorem one_bot:Tendsto onePrimitive atBot (𝓝 (-oneMass*π/2)):=by
  have E:=central_limit tendsto_inv_atBot_zero (eventually_ne_atBot 0)
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot)
  unfold onePrimitive
  convert (E.add (pair_bot (2*aHi))).add (pair_bot (2*aLo)) using 1
  rw [rootU_eq,rootV_eq]
  unfold oneMass
  congr 1
  linear_combination (Real.pi/2)*shiftD_sum

theorem oneReal_integrable:Integrable oneReal:=by
  have H:= (filled_integrable (Q:=1) (by decide)).re
  change Integrable (fun q:ℝ=>(oneKernel (q:ℂ)).re) at H
  simpa only [one_kernel_real,Complex.ofReal_re] using H

theorem actual_Qone_integral:(∫q:ℝ,rawKernel 1 q)=((oneMass*π:ℝ):ℂ):=by
  rw [actual_integral (by decide:0<1)]
  change (∫q:ℝ,oneKernel (q:ℂ))=_
  simp only [one_kernel_real,integral_complex_ofReal]
  rw [integral_of_hasDerivAt_of_tendsto one_jet oneReal_integrable one_bot one_top]
  congr 1
  ring

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_Qone_integral
