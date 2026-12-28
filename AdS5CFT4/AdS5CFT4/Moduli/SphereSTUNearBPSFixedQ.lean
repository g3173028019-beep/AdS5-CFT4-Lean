import AdS5CFT4.Moduli.SphereSTUNearBPS
/-! The same leading entropy/physical-energy ratio survives if one keeps
the actual Maxwell flux fixed, instead of the harmonic-function parameter.
This comparison uses the explicit positive solution of charge conservation. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real Filter Set
open scoped Topology

def fixedFluxParameter(L A h:ℝ):ℝ:=(sqrt (h^4+4*A^2/(1+h^2/L^2))-h^2)/2

theorem fixedFluxParameter_pos{L A h:ℝ}(Lp:0<L)(Ap:0<A):0<fixedFluxParameter L A h:=by
  unfold fixedFluxParameter
  have P:0<4*A^2/(1+h^2/L^2):=by positivity
  have E:h^2<sqrt (h^4+4*A^2/(1+h^2/L^2)):=by
    apply (lt_sqrt (sq_nonneg h)).2
    nlinarith only [P]
  linarith

theorem fixedFluxParameter_quadratic{L A h:ℝ}(Lp:0<L)(Ap:0<A):
    fixedFluxParameter L A h*(h^2+fixedFluxParameter L A h)*(1+h^2/L^2)=A^2:=by
  let D:=h^4+4*A^2/(1+h^2/L^2)
  have Dp:0<D:=by unfold D;positivity
  let s:=sqrt D
  have E:s^2=D:=sq_sqrt Dp.le
  have P:1+h^2/L^2≠0:=by positivity
  change ((s-h^2)/2)*(h^2+(s-h^2)/2)*(1+h^2/L^2)=A^2
  calc
    _=(s^2-h^4)/4*(1+h^2/L^2):=by ring
    _=_:=by rw [E];unfold D;field_simp [P,Lp.ne'] <;>ring

theorem keeps_actual_charge{L A h:ℝ}(Lp:0<L)(Ap:0<A):
    aAt L (fixedFluxParameter L A h) h=A:=by
  unfold aAt
  have E:=fixedFluxParameter_quadratic (h:=h) Lp Ap
  rw [show mAt L (fixedFluxParameter L A h) h+fixedFluxParameter L A h=
          (h^2+fixedFluxParameter L A h)*(1+h^2/L^2) by unfold mAt;ring]
  rw [←mul_assoc,E,sqrt_sq Ap.le]

theorem fixedFluxParameter_limit{L A:ℝ}(Lp:0<L)(Ap:0<A):
    Tendsto (fixedFluxParameter L A) (𝓝[>] (0:ℝ)) (𝓝 A):=by
  have C:Continuous (fixedFluxParameter L A):=by
    unfold fixedFluxParameter
    fun_prop (disch:=first | positivity | intro x; positivity)
  have E:fixedFluxParameter L A 0=A:=by
    unfold fixedFluxParameter
    simp only [zero_pow (by decide : 4≠0),zero_pow (by decide : 2≠0),zero_div,add_zero,
      zero_add,div_one,sub_zero]
    rw [show 4*A^2=(2*A)^2 by ring,sqrt_sq (by positivity)]
    ring
  simpa only [E] using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem fixed_physical_flux_thermodynamics{G L A:ℝ}(Gp:0<G)(Lp:0<L)(Ap:0<A):
    (∀h,charge G L h (fixedFluxParameter L A h)=normK G*A) ∧
    Tendsto (fun h=>entropy G h (fixedFluxParameter L A h)/
       physicalGap G L h (fixedFluxParameter L A h))
       (𝓝[>] (0:ℝ)) (𝓝 (2*Real.pi*sqrt A/(L*(1+A/L^2)))) ∧
    Tendsto (fun h=>entropy G h (fixedFluxParameter L A h)/
       referenceGap G L h (fixedFluxParameter L A h))
       (𝓝[>] (0:ℝ)) (𝓝 ((4*Real.pi/3)*sqrt A/(L*(1+A/L^2)))):=by
  constructor
  · intro h
    unfold charge normK
    rw [keeps_actual_charge Lp Ap]
    ring
  exact two_ratios_path Gp Lp Ap _ (fixedFluxParameter_limit Lp Ap)
    (.of_forall fun _=>fixedFluxParameter_pos Lp Ap)

#print axioms keeps_actual_charge
#print axioms fixed_physical_flux_thermodynamics
end AdS5CFT4.Moduli.SphereSTUOne
