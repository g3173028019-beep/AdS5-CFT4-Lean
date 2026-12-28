import AdS5CFT4.Gauge.LightconeIngoing
import Mathlib.Analysis.Calculus.MeanValue
/-! Actual conserved Lorentzian Maxwell Wronskian. Its horizon value is
the norm of the genuine singular ingoing factor times the local clock;
that norm is not silently discarded. This independently fixes the
finite nonzero UV source and the physical lightlike spectral function. -/
noncomputable section
namespace AdS5CFT4.Gauge.Lightcone
open Complex Filter Set
open scoped Topology ComplexConjugate

def fr(u:ℝ):ℝ:=1-u^2
def current(w u:ℝ):ℝ:=fr u*(conj (mode w u)*first w u).im
def source(w:ℝ):ℂ:=mode w 0

theorem current_jet {w u:ℝ}(wp:0<w)(p:-1<u)(q:u<1):
    HasDerivAt (current w) 0 u:=by
  obtain ⟨A,B⟩:=mode_jet wp p q
  have C:HasDerivAt (fun x=>conj (mode w x)) (conj (first w u)) u:=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u A
  have D:=imCLM.hasFDerivAt.comp_hasDerivAt u (C.mul B)
  have F:HasDerivAt fr (-2*u) u:=by unfold fr;convert (hasDerivAt_pow 2 u).const_sub 1 using 1 <;>ring
  have J:=F.mul D
  unfold current
  apply J.congr_deriv
  have nZ:(conj (first w u)*first w u).im=0:=by simp [mul_im,mul_re];ring
  have nY:(conj (mode w u)*mode w u).im=0:=by simp [mul_im,mul_re];ring
  have E:=original_lightlike_ode wp p q
  have K:((fr u^2:ℝ):ℂ)*(conj (mode w u)*second w u)-
      ((2*u*fr u:ℝ):ℂ)*(conj (mode w u)*first w u)+
      ((w^2*u:ℝ):ℂ)*(conj (mode w u)*mode w u)=0:=by
    unfold fr
    push_cast
    unfold f at E
    linear_combination conj (mode w u)*E
  have R:=congrArg Complex.im K
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.zero_im,nY,mul_zero] at R
  have Fp:0<fr u:=by unfold fr;nlinarith
  have V:(fr u)*(fr u*(conj (mode w u)*second w u).im-2*u*(conj (mode w u)*first w u).im)=0:=by
    simp only [Complex.mul_im]
    linear_combination R
  have Z:fr u*(conj (mode w u)*second w u).im-2*u*(conj (mode w u)*first w u).im=0:=
    (mul_eq_zero.mp V).resolve_left Fp.ne'
  change -2*u*(conj (mode w u)*first w u).im+fr u*
    (conj (first w u)*first w u+conj (mode w u)*second w u).im=0
  rw [Complex.add_im,nZ,zero_add]
  linarith

theorem current_const {w u:ℝ}(wp:0<w)(p:0≤u)(q:u<1):current w u=current w 0:=by
  have C:=constant_of_has_deriv_right_zero (a:=0) (b:=u) (f:=current w)
    (fun x hx=>(current_jet wp (by linarith [hx.1]) (hx.2.trans_lt q)).continuousAt.continuousWithinAt)
    (fun x hx=>(current_jet wp (by linarith [hx.1]) (hx.2.trans q)).hasDerivWithinAt)
  exact C u ⟨p,le_rfl⟩

theorem source_value(w:ℝ):source w=gauss w (1/2):=by
  simp [source,mode,prefactor,zc]

theorem phase_flux_factor {w u:ℝ}(p:-1<u)(q:u<1):
    fr u*(logD w (u:ℂ)).im=w*(1+u)/2:=by
  have A:1-u≠0:=(sub_pos.mpr q).ne'
  have B:1+u≠0:=(show 0<1+u by linarith).ne'
  unfold fr logD leftExp rightExp
  have E:(1-(u:ℂ))=((1-u:ℝ):ℂ):=by push_cast;ring
  have R:(1+(u:ℂ))=((1+u:ℝ):ℂ):=by push_cast;ring
  rw [E,R]
  simp [Complex.div_im,Complex.mul_im,Complex.mul_re,Complex.normSq_ofReal]
  have S:Complex.normSq (1-(u:ℂ))=(1-u)^2:=by
    rw [E,Complex.normSq_ofReal];ring
  rw [S]
  field_simp [A,B]
  ring

theorem true_current_formula {w u:ℝ}(p:-1<u)(q:u<1):
    current w u=Real.exp (-w*Real.log (1+u))*
      (w*(1+u)/2*Complex.normSq (gauss w (zc u))-
        fr u/2*(conj (gauss w (zc u))*gaussD w (zc u)).im):=by
  let P:=prefactor w u
  let Y:=gauss w (zc u)
  let D:=gaussD w (zc u)
  let A:=logD w (u:ℂ)
  have E:(conj (P*Y)*(P*(A*Y-D/2)))=
      (P*conj P)*(A*(Y*conj Y)-(conj Y*D)/2):=by
    rw [map_mul];ring
  unfold current mode first
  change fr u*(conj (P*Y)*(P*(A*Y-D/2))).im=_
  rw [E,Complex.mul_conj,Complex.mul_conj]
  have J:fr u*A.im=w*(1+u)/2:=phase_flux_factor p q
  have N:Complex.normSq P=Real.exp (-w*Real.log (1+u)):=prefactor_norm w u
  rw [←N]
  simp only [Complex.mul_im,Complex.mul_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,mul_zero,zero_sub,sub_zero,Complex.div_ofNat_im]
  dsimp only [Y,D] at *
  linear_combination (Complex.normSq P*Complex.normSq (gauss w (zc u)))*J

theorem gaussD_horizon_limit {w:ℝ}(wp:0<w):
    Tendsto (fun u:ℝ=>gaussD w (zc u)) (𝓝[<] 1) (𝓝 (gaussD w 0)):=by
  have E:zc (1:ℂ)=0:=by norm_num [zc]
  have H:=((actual_gauss wp (show ‖(0:ℂ)‖<1 by norm_num)).2.1).continuousAt.tendsto
  have Z:Continuous (fun u:ℝ=>zc (u:ℂ)):=by unfold zc;fun_prop
  have V:Tendsto (fun u:ℝ=>zc (u:ℂ)) (𝓝[<] 1) (𝓝 (0:ℂ)):=by
    simpa only [Complex.ofReal_one,E] using (Z.tendsto 1).mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def] using H.comp V

theorem horizon_flux {w:ℝ}(wp:0<w):
    Tendsto (current w) (𝓝[<] 1) (𝓝 (w*Real.exp (-w*Real.log 2))) :=by
  have C:ContinuousAt (fun u:ℝ=>Real.exp (-w*Real.log (1+u))) 1:=by fun_prop (disch:=norm_num)
  have Ce:Tendsto (fun u:ℝ=>Real.exp (-w*Real.log (1+u))) (𝓝[<] 1)
      (𝓝 (Real.exp (-w*Real.log 2))) :=by
    convert C.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[<](1:ℝ)≤𝓝 1) using 1 <;> norm_num
  have A:=incoming_regular wp
  have B:=gaussD_horizon_limit wp
  have N:=Complex.continuous_normSq.continuousAt.tendsto.comp A
  have W:= (Complex.continuous_im.continuousAt.tendsto.comp ((Complex.continuous_conj.continuousAt.tendsto.comp A).mul B))
  have K:Continuous (fun u:ℝ=>w*(1+u)/2):=by fun_prop
  have F:Continuous (fun u:ℝ=>fr u/2):=by unfold fr;fun_prop
  have U: Tendsto (fun u:ℝ=>w*(1+u)/2) (𝓝[<] 1) (𝓝 w):=by
    convert (K.tendsto 1).mono_left (nhdsWithin_le_nhds:𝓝[<](1:ℝ)≤𝓝 1) using 1 <;> norm_num
  have V:Tendsto (fun u:ℝ=>fr u/2) (𝓝[<] 1) (𝓝 0):=by
    simpa [fr] using (F.tendsto 1).mono_left nhdsWithin_le_nhds
  have M:=Ce.mul ((U.mul N).sub (V.mul W))
  apply (show Tendsto (fun u:ℝ=>Real.exp (-w*Real.log (1+u))*
      (w*(1+u)/2*Complex.normSq (gauss w (zc u))-
       fr u/2*(conj (gauss w (zc u))*gaussD w (zc u)).im))
      (𝓝[<] 1) (𝓝 (w*Real.exp (-w*Real.log 2))) by simpa [Function.comp_def,mul_comm] using M).congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1:ℝ)<1))] with u hq hp
  exact (true_current_formula hp hq).symm

theorem uv_flux {w:ℝ}(wp:0<w):current w 0=w*Real.exp (-w*Real.log 2):=by
  have M:Tendsto (current w) (𝓝[<] 1) (𝓝 (current w 0)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu hp
    exact (current_const wp hp.le hu).symm
  exact tendsto_nhds_unique M (horizon_flux wp)

theorem source_nonzero {w:ℝ}(wp:0<w):source w≠0:=by
  intro Z
  have J:=uv_flux wp
  change fr 0*(conj (source w)*first w 0).im=w*Real.exp (-w*Real.log 2) at J
  rw [Z,map_zero,zero_mul,Complex.zero_im,mul_zero] at J
  exact (mul_pos wp (Real.exp_pos _)).ne' J.symm

#print axioms current_jet
#print axioms horizon_flux
#print axioms source_nonzero
end AdS5CFT4.Gauge.Lightcone
