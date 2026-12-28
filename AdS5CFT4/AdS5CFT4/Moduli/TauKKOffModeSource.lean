import AdS5CFT4.Moduli.TauKKOffModeGlobal
import AdS5CFT4.Moduli.TauKKOffModeEquation
/-! Failure of the pure single angular mode to close under the
nonlinear disk wave-map term on the fixed product metric.
The mode family is the actual global free ground wave, not an
arbitrary spacetime-independent source put into the nonlinear
equation. Metric and RR response are not included here. -/
noncomputable section
namespace AdS5CFT4.Moduli.TauOffMode
open AdS5CFT4.Protected KK.ThreeForm Complex Real Filter MeasureTheory
open scoped ComplexConjugate Topology

def wField(L x e:ℝ)(s:RoundFive.S):ℂ:=(e:ℂ)*(ground L x:ℂ)*Y s

-- Nonlinear term supplied by the actual target-connection readout,
-- evaluated on the genuine product bilinear derivative of the
-- first-order mode. e is the real overall amplitude.
def source(L x e:ℝ)(s:RoundFive.S):ℂ:=
  2*conj (wField L x e s)*(e:ℂ)^2*productBilinear L x s/(1-(normSq (wField L x e s):ℂ))

def coefficient(L x:ℝ):ℝ:=48*(ground L x)^3/L^2
def cubic(L x:ℝ)(s:RoundFive.S):ℂ:=(coefficient L x:ℂ)*(u s:ℂ)*Y s

theorem actual_source_scaled {L x e:ℝ}(Lp:0<L)(x1:x<1)(he:e≠0)(s:RoundFive.S):
    source L x e s/(e:ℂ)^3=
      cubic L x s/(1-((e^2*(ground L x)^2*u s:ℝ):ℂ)):=by
  unfold source wField cubic coefficient
  rw [actual_product_bilinear Lp x1]
  simp only [map_mul,Complex.conj_ofReal,normSq_mul,normSq_ofReal]
  push_cast
  have E:conj (Y s)*Y s=(u s:ℂ):=by unfold u;rw [←normSq_eq_conj_mul_self]
  calc
    _=((e:ℂ)^3/(e:ℂ)^3)*(48*(ground L x:ℂ)^3/(L:ℂ)^2)*
      (conj (Y s)*Y s)*Y s/(1-(e:ℂ)^2*(ground L x:ℂ)^2*(u s:ℂ)):=by
      unfold u;push_cast;rw [normSq_eq_conj_mul_self];ring
    _=_:=by
      rw [div_self (pow_ne_zero _ (by exact_mod_cast he)),one_mul,E]

theorem actual_cubic_source {L x:ℝ}(Lp:0<L)(x1:x<1)(s:RoundFive.S):
    Tendsto (fun e:ℝ=>source L x e s/(e:ℂ)^3) (𝓝[≠] 0) (𝓝 (cubic L x s)):=by
  have C:ContinuousAt (fun e:ℝ=>cubic L x s/(1-((e^2*(ground L x)^2*u s:ℝ):ℂ))) 0:=by
    fun_prop (disch:=norm_num)
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] (0:ℝ)≤𝓝 0)
  have J:(fun e:ℝ=>source L x e s/(e:ℂ)^3)=ᶠ[𝓝[≠] 0]
      (fun e:ℝ=>cubic L x s/(1-((e^2*(ground L x)^2*u s:ℝ):ℂ))) :=by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact actual_source_scaled Lp x1 he s
  have R:cubic L x s/(1-(((0:ℝ)^2*(ground L x)^2*u s:ℝ):ℂ))=cubic L x s:=by simp
  rw [R] at T
  exact T.congr' J.symm

theorem actual_cubic_mode_split(L x:ℝ)(s:RoundFive.S):
    cubic L x s=(coefficient L x:ℂ)*(Y s/8+H s):=by
  unfold cubic
  rw [mul_assoc,actual_cubic_split]

theorem actual_off_projection (L x:ℝ):
    (∫s:RoundFive.S,conj (H s)*cubic L x s ∂RoundFive.angular)=
      ((coefficient L x*π^3/3840:ℝ):ℂ):=by
  have E(s:RoundFive.S):conj (H s)*cubic L x s=
      ((coefficient L x*(u s^3-(1/8:ℝ)*u s^2):ℝ):ℂ):=by
    unfold cubic H
    rw [map_mul,map_sub,Complex.conj_ofReal]
    norm_num
    rw [show conj (8:ℂ)=8 by change conj ((8:ℝ):ℂ)=((8:ℝ):ℂ);exact Complex.conj_ofReal _]
    have F:conj (Y s)*Y s=(u s:ℂ):=by unfold u;rw [←normSq_eq_conj_mul_self]
    push_cast
    calc
      _=(coefficient L x:ℂ)*(u s:ℂ)*((u s:ℂ)-1/8)*(conj (Y s)*Y s):=by ring
      _=_:=by rw [F];ring
  simp_rw [E,integral_complex_ofReal,integral_const_mul]
  rw [integral_sub (u_int 3) ((u_int 2).const_mul _),integral_const_mul,u_measured,u_measured]
  push_cast
  ring

theorem genuine_off_mode_source {L x:ℝ}(Lp:0<L)(x1:x<1):
    0<(∫s:RoundFive.S,conj (H s)*cubic L x s ∂RoundFive.angular).re:=by
  rw [actual_off_projection]
  change 0<coefficient L x*π^3/3840
  unfold coefficient
  have G:=ground_pos Lp x1
  positivity

#print axioms actual_cubic_source
#print axioms actual_off_projection
#print axioms genuine_off_mode_source
end AdS5CFT4.Moduli.TauOffMode
