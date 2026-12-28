import AdS5CFT4.Gauge.STUOpticalMatrixFamily
import AdS5CFT4.Gauge.STUIncoherentMatrix
/-! Exact dissipative flux for the source-normalized three-current
small-frequency family. Purely imaginary frequency convention s=iω.
No expansion of the potentially singular reactive UV momentum is
required: its imaginary bilinear has a finite constant limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Real Complex Filter Set Matrix
open STURCurrentMode (EFMode efMomentum)
open ShearVolterra (Seg)
open scoped Topology ComplexConjugate BigOperators
def freq(ω:ℝ):ℂ:=Complex.I*(ω:ℂ)
def power{P:Params}{ω:ℝ}(m:EFMode P.Q P.h (freq ω))(u:ℝ):ℝ:=
  (∑i:I,conj (m.a u i)*efMomentum P.Q P.h (freq ω) m.a m.da u i).im
theorem power_jet{P:Params}{ω:ℝ}(m:EFMode P.Q P.h (freq ω)){u:ℝ}(hu:u∈Set.Ioo 0 1):
    HasDerivAt (power (P:=P) m) 0 u:=by
  have D(i:I):HasDerivAt (fun t=>conj (m.a t i)*efMomentum P.Q P.h (freq ω) m.a m.da t i)
      (conj (m.da u i)*efMomentum P.Q P.h (freq ω) m.a m.da u i+
      conj (m.a u i)*((freq ω)*(STURCurrentMode.α P.Q P.h u i:ℂ)*m.da u i+
        (mass P.Q P.h u:ℂ)*(b P i:ℂ)*STURCurrentMode.overlapC P.Q (m.a u))) u:=
    (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (m.aj u hu i)).mul (m.pj u hu i)
  unfold power
  simp only [Fin.sum_univ_three]
  apply (imCLM.hasFDerivAt.comp_hasDerivAt u (((D 0).add (D 1)).add (D 2))).congr_deriv
  unfold efMomentum freq STURCurrentMode.overlapC b
  simp [Fin.sum_univ_three,mul_re,mul_im,add_im,sub_im,conj_re,conj_im]
  ring
theorem power_constant{P:Params}{ω:ℝ}(m:EFMode P.Q P.h (freq ω))
    {u v:ℝ}(hu:u∈Set.Ioo 0 1)(hv:v∈Set.Ioo 0 1):
    power (P:=P) m u=power (P:=P) m v:=by
  have D:∀x∈Set.Ioo (0:ℝ) 1,HasDerivAt (power (P:=P) m) 0 x:=fun x hx=>power_jet (P:=P) m hx
  have M:MonotoneOn (power (P:=P) m) (Set.Ioo 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun x hx=>(D x hx).continuousAt.continuousWithinAt)
    · intro x hx;rw [isOpen_Ioo.interior_eq] at hx;exact (D x hx).differentiableAt.differentiableWithinAt
    · intro x hx;rw [isOpen_Ioo.interior_eq] at hx;rw [(D x hx).deriv]
  have N:AntitoneOn (power (P:=P) m) (Set.Ioo 0 1):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) (fun x hx=>(D x hx).continuousAt.continuousWithinAt)
    · intro x hx;rw [isOpen_Ioo.interior_eq] at hx;exact (D x hx).differentiableAt.differentiableWithinAt
    · intro x hx;rw [isOpen_Ioo.interior_eq] at hx;rw [(D x hx).deriv]
  rcases le_total u v with h|h
  · exact le_antisymm (M hu hv h) (N hu hv h)
  · exact le_antisymm (N hv hu h) (M hv hu h)
def hPower{P:Params}{ω:ℝ}(m:EFMode P.Q P.h (freq ω)):ℝ:=
  -ω*∑i:I,STURCurrentMode.α P.Q P.h 1 i*((m.a 1 i).re^2+(m.a 1 i).im^2)
theorem power_horizon{P:Params}{ω:ℝ}(m:EFMode P.Q P.h (freq ω))
    (A:∀i,ContinuousAt (fun u=>m.a u i) 1)(D:∀i,ContinuousAt (fun u=>m.da u i) 1):
    Tendsto (power (P:=P) m) (𝓝[<] (1:ℝ)) (𝓝 (hPower (P:=P) m)):=by
  have C (i:I) : Tendsto (fun u=>conj (m.a u i)*efMomentum P.Q P.h (freq ω) m.a m.da u i)
    (𝓝[<] (1:ℝ)) (𝓝 (conj (m.a 1 i)*(-freq ω*(STURCurrentMode.α P.Q P.h 1 i:ℂ)*m.a 1 i))) :=by
    have H: Tendsto (fun u=>m.a u i) (𝓝[<] (1:ℝ)) (𝓝 (m.a 1 i)) :=
      (A i).tendsto.mono_left nhdsWithin_le_nhds
    have V:Tendsto (fun u=>m.da u i) (𝓝[<] (1:ℝ)) (𝓝 (m.da 1 i)):=
      (D i).tendsto.mono_left nhdsWithin_le_nhds
    have K: Tendsto (fun u=>(STURCurrentMode.K P.Q P.h u i:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
      simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp (STURCurrentMode.K_horizon P.Q P.h P.qp i)
    have α0:Tendsto (fun u=>(STURCurrentMode.α P.Q P.h u i:ℂ)) (𝓝[<] (1:ℝ))
      (𝓝 (STURCurrentMode.α P.Q P.h 1 i:ℂ)):=
      (continuous_ofReal.continuousAt.tendsto.comp ((STURCurrentMode.continuous_alpha_horizon P.Q P.h P.qp i).tendsto.mono_left nhdsWithin_le_nhds))
    simpa [efMomentum,neg_mul] using (Complex.continuous_conj.continuousAt.tendsto.comp H).mul
      ((K.mul V).sub ((α0.const_mul (freq ω)).mul H))
  have E:=continuous_im.continuousAt.tendsto.comp (((C 0).add (C 1)).add (C 2))
  have F:((conj (m.a 1 0)*(-freq ω*(STURCurrentMode.α P.Q P.h 1 0:ℂ)*m.a 1 0)+
      conj (m.a 1 1)*(-freq ω*(STURCurrentMode.α P.Q P.h 1 1:ℂ)*m.a 1 1))+
      conj (m.a 1 2)*(-freq ω*(STURCurrentMode.α P.Q P.h 1 2:ℂ)*m.a 1 2)).im=hPower (P:=P) m:=by
    unfold hPower freq;simp [Fin.sum_univ_three,mul_re,mul_im,add_im,conj_re,conj_im];ring
  rw [←F]
  unfold power
  simpa only [Fin.sum_univ_three,Function.comp_def,Pi.add_apply] using E
#print axioms power_constant
#print axioms power_horizon
end AdS5CFT4.Gauge.STUOptical
