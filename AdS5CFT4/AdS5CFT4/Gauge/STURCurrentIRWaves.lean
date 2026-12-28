import AdS5CFT4.Gauge.STURCurrentIRSpectrum
/-! Exact incoming AdS2 profiles for the independently obtained
kinetic-normalized masses m²L₂²=0 and 2. In x=1/ρ, the selected
radial equation is F″=(s²+m²L₂²/x²)F, s=-iω in retarded signature.
Actual ordinary derivatives, unit growing UV coefficient and
horizon phase readout are verified; full outer matching is separate. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentIR
open Real Complex Filter Set
open scoped Topology ComplexConjugate

def F0 (s:ℂ)(x:ℝ):ℂ:=Complex.exp (-s*(x:ℂ))
def D0 (s:ℂ)(x:ℝ):ℂ:=-s*F0 s x
def F2 (s:ℂ)(x:ℝ):ℂ:=((x:ℂ)⁻¹+s)*F0 s x
def D2 (s:ℂ)(x:ℝ):ℂ:=(-((x:ℂ)⁻¹)^2-s*(x:ℂ)⁻¹-s^2)*F0 s x

theorem F0_jet (s:ℂ)(x:ℝ):HasDerivAt (F0 s) (D0 s x) x:=by
  apply ((((hasDerivAt_id' x).ofReal_comp).const_mul (-s)).cexp).congr_deriv
  unfold D0 F0
  simp;ring

theorem F0_equation (s:ℂ)(x:ℝ):
    HasDerivAt (deriv (F0 s)) (s^2*F0 s x) x:=by
  have E:deriv (F0 s)=D0 s:=funext fun z=>(F0_jet s z).deriv
  rw [E]
  unfold D0
  apply ((F0_jet s x).const_mul (-s)).congr_deriv
  unfold STURCurrentIR.D0
  ring

theorem inv_jet {x:ℝ}(xn:x≠0):
    HasDerivAt (fun z:ℝ=>(z:ℂ)⁻¹) (-((x:ℂ)⁻¹)^2) x:=by
  have D:= (hasDerivAt_inv xn).ofReal_comp
  convert D using 1
  · funext z;push_cast;rfl
  · push_cast;ring

theorem F2_jet (s:ℂ){x:ℝ}(xp:0<x):
    HasDerivAt (F2 s) (D2 s x) x:=by
  unfold F2 D2
  apply (((inv_jet xp.ne').add_const s).mul (F0_jet s x)).congr_deriv
  unfold D0
  ring

theorem F2_equation (s:ℂ){x:ℝ}(xp:0<x):
    HasDerivAt (deriv (F2 s)) ((s^2+2/(x:ℂ)^2)*F2 s x) x:=by
  have A:=inv_jet xp.ne'
  have P:=(((A.pow 2).neg).sub (A.const_mul s)).sub_const (s^2)
  have D:HasDerivAt (D2 s) ((s^2+2/(x:ℂ)^2)*F2 s x) x:=by
    apply (P.mul (F0_jet s x)).congr_deriv
    unfold F2 D0
    simp only [Pi.pow_apply,Pi.neg_apply,Pi.sub_apply]
    ring
  apply D.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds xp] with z hz
  exact (F2_jet s hz).deriv

theorem exact_H_phase (s:ℂ)(x:ℝ):
    Complex.exp (s*(x:ℂ))*F0 s x=1 ∧
    Complex.exp (s*(x:ℂ))*F2 s x=(x:ℂ)⁻¹+s:=by
  have E:Complex.exp (s*(x:ℂ))*F0 s x=1:=by
    unfold F0;rw [←Complex.exp_add,show s*(x:ℂ)+(-s)*(x:ℂ)=0 by ring,Complex.exp_zero]
  refine ⟨E,?_⟩
  unfold F2
  calc _=((x:ℂ)⁻¹+s)*(Complex.exp (s*(x:ℂ))*F0 s x):=by ring
       _=_:=by rw [E,mul_one]

theorem F0_UV(s:ℂ):Tendsto (F0 s) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have C:ContinuousAt (F0 s) (0:ℝ):=(F0_jet s 0).continuousAt
  simpa [F0] using C.tendsto.mono_left nhdsWithin_le_nhds

theorem F2_UV(s:ℂ):
    Tendsto (fun x:ℝ=>(x:ℂ)*F2 s x) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have T:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have E:=((T.const_mul s).const_add 1).mul (F0_UV s)
  simp only [mul_zero,add_zero,one_mul] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with x (xp:0<x)
  unfold F2
  field_simp [Complex.ofReal_ne_zero.mpr xp.ne'] <;>ring

theorem F0_decay {s:ℂ}(sp:0<s.re):Tendsto (F0 s) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have E:=Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr sp))
  apply E.congr
  intro x;simp [F0,Complex.norm_exp,Complex.mul_re]

theorem F2_decay {s:ℂ}(sp:0<s.re):Tendsto (F2 s) atTop (𝓝 0):=by
  have V:=((Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.comp
    (tendsto_inv_atTop_zero (𝕜:=ℝ))).add_const s
  have H:=V.mul (F0_decay sp)
  change Tendsto (fun x:ℝ=>((x:ℂ)⁻¹+s)*F0 s x) atTop (𝓝 0)
  simpa [Function.comp_def,Complex.ofReal_inv] using H

/-- Actual pure phase modulus at physical real ω, not a Euclidean
frequency-dependent fit to the response. -/
theorem phase_sq (ω x:ℝ):
    conj (F0 (-Complex.I*(ω:ℂ)) x)*F0 (-Complex.I*(ω:ℂ)) x=1:=by
  have H:‖F0 (-Complex.I*(ω:ℂ)) x‖=1:=by
    simp [F0,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have A:=AdS5CFT4.Gauge.KIAll.General.conj_sq (F0 (-Complex.I*(ω:ℂ)) x)
  have N:AdS5CFT4.Gauge.KIAll.absSq (F0 (-Complex.I*(ω:ℂ)) x)=1:=by
    unfold AdS5CFT4.Gauge.KIAll.absSq
    rw [pow_two,pow_two,←Complex.normSq_apply,Complex.normSq_eq_norm_sq,H];norm_num
  rw [N] at A
  simpa using A

theorem actual_massless_flux (ω x:ℝ):
    (conj (F0 (-Complex.I*(ω:ℂ)) x)*D0 (-Complex.I*(ω:ℂ)) x).im=ω:=by
  unfold D0
  rw [show conj (F0 (-Complex.I*(ω:ℂ)) x)*(-(-Complex.I*(ω:ℂ))*F0 (-Complex.I*(ω:ℂ)) x)=
      -(-Complex.I*(ω:ℂ))*(conj (F0 (-Complex.I*(ω:ℂ)) x)*F0 (-Complex.I*(ω:ℂ)) x) by ring,
      phase_sq]
  simp [Complex.mul_im]

theorem actual_massive_flux (ω x:ℝ):
    (conj (F2 (-Complex.I*(ω:ℂ)) x)*D2 (-Complex.I*(ω:ℂ)) x).im=ω^3:=by
  let s:ℂ:= -Complex.I*(ω:ℂ)
  change (conj (F2 s x)*D2 s x).im=_
  have E:conj (F2 s x)*D2 s x=
      conj ((x:ℂ)⁻¹+s)*(-((x:ℂ)⁻¹)^2-s*(x:ℂ)⁻¹-s^2)*
        (conj (F0 s x)*F0 s x):=by unfold F2 D2;rw [map_mul];ring
  rw [E,show conj (F0 s x)*F0 s x=1 from phase_sq ω x,mul_one]
  unfold s
  rw [←Complex.ofReal_inv]
  simp [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,pow_two]
  ring

#print axioms F0_equation
#print axioms F2_equation
#print axioms F2_UV
#print axioms actual_massless_flux
#print axioms actual_massive_flux
end AdS5CFT4.Gauge.STURCurrentIR
