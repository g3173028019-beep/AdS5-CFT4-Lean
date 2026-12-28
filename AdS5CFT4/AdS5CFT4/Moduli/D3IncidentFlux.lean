import AdS5CFT4.Moduli.D3PlaneRadialWave
import AdS5CFT4.Moduli.D3ConservedWaves

/-! The incoming spherical weight of a *unit plane wave* is fixed by
the regular angular average and the free Jost solution. This avoids
assuming the often-quoted optical 32π² factor as a boundary input. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Plane
open Complex Real Set Filter
open scoped Topology
def regG(x:ℝ):ℂ:=(x:ℂ)^4*av 0 x
def regV(x:ℝ):ℂ:=4*(x:ℂ)^3*av 0 x+(x:ℂ)^4*av 1 x
theorem coordpow (n:ℕ)(t:ℝ):HasDerivAt (fun y:ℝ↦(y:ℂ)^n) ((n:ℂ)*(t:ℂ)^(n-1)) t:=by
  simpa using ((hasDerivAt_id t).fun_pow n).ofReal_comp
def projected:Near.Data 0 where
  g:=regG
  v:=regV
  d:=fun x _↦by apply ((coordpow 4 x).fun_mul (av_jet 0 x)).congr_deriv;simp [regV]
  dd:=fun x hx↦by
    have nx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
    have ja:=(((coordpow 3 x).fun_mul (av_jet 0 x)).const_mul (4:ℂ))
    have jb:=(coordpow 4 x).fun_mul (av_jet 1 x)
    have eq:regV=fun x:ℝ↦4*((x:ℂ)^3*av 0 x)+(x:ℂ)^4*av 1 x:=by funext t;unfold regV;ring
    rw [eq];apply (ja.fun_add jb).congr_deriv
    unfold Near.V regG;norm_num;field_simp
    linear_combination (norm:=ring_nf) (x:ℂ)*regular_wave x

theorem free_edge_slope:Tendsto (fun x:ℝ↦(x:ℂ)*Jost.freeV x) (𝓝[>] 0) (𝓝 0) :=by
  have sm:Tendsto (fun x:ℝ↦x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have csm:Tendsto (fun x:ℝ↦(x:ℂ)) (𝓝[>] 0) (𝓝 0):=by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp sm
  have half:Tendsto (fun x:ℝ↦(x:ℂ)*Jost.phase x*Jost.J (1/2) x) (𝓝[>] 0) (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have m:=sm.mul (((sm.const_mul 2).const_add 1).mul_const Jost.b0|>.add_const Jost.b1)
    simp only [mul_zero,zero_add,zero_mul] at m
    apply squeeze_zero' (.of_forall fun _↦norm_nonneg _) _ m
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x ht
    have h:0<x:=ht
    have o:‖Jost.phase x‖=1:=by simp [Jost.phase,Complex.norm_exp]
    simp only [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos h,o,mul_one];apply mul_le_mul_of_nonneg_left (Jost.half_bound h) h.le
  have r:=(csm.mul Jost.free_origin).const_mul I
  have other:=(half.const_mul 3).div_const (Jost.Z:ℂ)
  have both:=r.add other;simp only [zero_mul,mul_zero,zero_div,add_zero] at both
  apply both.congr;intro x;simp [Jost.freeG,Jost.freeV,Jost.Jp];ring

theorem flux_reading {x:ℝ}(hx:0<x):
    Near.scaledW projected Jost.freeData x=
    av 0 x*((x:ℂ)*Jost.freeV x-4*Jost.freeG x)-(x:ℂ)*av 1 x*Jost.freeG x :=by
  have nz:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
  simp only [Near.scaledW,projected,Jost.freeData,regG,regV];field_simp;ring
theorem from_plane{x:ℝ}(hx:0<x):Near.scaledW projected Jost.freeData x= -4*Jost.freeDatum :=by
  have h0:Tendsto (av 0) (𝓝[>] 0) (𝓝 1):=by simpa [incident_zero] using ((av_jet 0 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h1:Tendsto (av 1) (𝓝[>] 0) (𝓝 (av 1 0)):=(av_jet 1 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have sm:Tendsto (fun x:ℝ↦(x:ℂ)) (𝓝[>] 0) (𝓝 0):=by simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have lim:=(h0.mul (free_edge_slope.sub (Jost.free_origin.const_mul 4))).sub ((sm.mul h1).mul Jost.free_origin)
  simp only [zero_mul,sub_zero,zero_sub,one_mul] at lim
  have l:Tendsto (Near.scaledW projected Jost.freeData) (𝓝[>] 0) (𝓝 (-4*Jost.freeDatum)):=by
    convert lim.congr' (by filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using (flux_reading hy).symm) using 2 <;> ring
  have lc:Tendsto (Near.scaledW projected Jost.freeData) (𝓝[>] 0) (𝓝 (Near.scaledW projected Jost.freeData x)):=by
    apply tendsto_const_nhds.congr';filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht using Near.conserved _ _ hx ht
  exact tendsto_nhds_unique lc l
theorem plane_flux_weight{x:ℝ}(hx:0<x):‖Near.scaledW projected Jost.freeData x/(2*I)‖^2=32/π :=by
  rw [from_plane hx];simp only [norm_div,norm_mul,norm_neg,Complex.norm_ofNat,norm_I,mul_one,div_pow,mul_pow,Jost.datum_norm];ring

#print axioms plane_flux_weight
end AdS5CFT4.Moduli.Absorb.Plane
