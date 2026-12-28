import AdS5CFT4.Gauge.KIChargedScalarFullRawStatic
/-! Radial equations for the exterior in the variable ξ = ψ − 6qu²φ. See arXiv:0911.0679v2. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelicalExterior
open Real Complex Set
abbrev exterior:=KIAll.exterior
def B(q u:ℝ):ℝ:=1-(1+q^2)*u^4+q^2*u^6
def Bd(q u:ℝ):ℝ:= -4*(1+q^2)*u^3+6*q^2*u^5
theorem Bjet(q u:ℝ):HasDerivAt (B q) (Bd q u) u:=by
  unfold B Bd
  convert (((hasDerivAt_pow 4 u).const_mul (1+q^2)).const_sub 1).add
    ((hasDerivAt_pow 6 u).const_mul (q^2)) using 1 <;>ring
def rad(q u:ℝ)(U DU DDU:ℂ):ℂ:=
  (B q u:ℝ)*DDU+(Bd q u-B q u/u:ℝ)*DU
def weighted(q u:ℝ)(U DU DDU:ℂ):ℂ:=
  (1/u:ℝ)*((Bd q u*u^3+3*B q u*u^2:ℝ)*(DU/(u:ℂ)^2-2*U/(u:ℂ)^3)+
    (B q u*u^3:ℝ)*(DDU/(u:ℂ)^2-4*DU/(u:ℂ)^3+6*U/(u:ℂ)^4))
theorem inverse_square_jet{u:ℝ}(hu:0<u){U DU:ℝ→ℂ}{DDU:ℂ}
    (D:HasDerivAt U (DU u) u)(F:HasDerivAt DU DDU u):
    HasDerivAt (fun t=>U t/(t:ℂ)^2) (DU u/(u:ℂ)^2-2*U u/(u:ℂ)^3) u ∧
    HasDerivAt (fun t=>DU t/(t:ℂ)^2-2*U t/(t:ℂ)^3)
      (DDU/(u:ℂ)^2-4*DU u/(u:ℂ)^3+6*U u/(u:ℂ)^4) u:=by
  have U0:= (hasDerivAt_id' u).ofReal_comp
  have N:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.ne'
  refine ⟨?_,?_⟩
  · apply (D.div (U0.pow 2) (pow_ne_zero _ N)).congr_deriv
    simp only [Pi.pow_apply,Complex.ofReal_one]
    field_simp [N] <;>ring
  · apply ((F.div (U0.pow 2) (pow_ne_zero _ N)).sub
      ((D.const_mul (2:ℂ)).div (U0.pow 3) (pow_ne_zero _ N))).congr_deriv
    simp only [Pi.pow_apply,Complex.ofReal_one]
    field_simp [N] <;>ring
theorem weighted_actual(q:ℝ){u:ℝ}(hu:0<u){U DU:ℝ→ℂ}{DDU:ℂ}
    (D:HasDerivAt U (DU u) u)(F:HasDerivAt DU DDU u):
    HasDerivAt (fun t=>(B q t*t^3:ℝ)*(DU t/(t:ℂ)^2-2*U t/(t:ℂ)^3))
      ((u:ℂ)*weighted q u (U u) (DU u) DDU) u:=by
  apply (((Bjet q u).fun_mul (hasDerivAt_pow 3 u)).ofReal_comp.fun_mul
    (inverse_square_jet hu D F).2).congr_deriv
  unfold weighted
  push_cast
  field_simp [ofReal_ne_zero.mpr hu.ne'] <;>ring
theorem weighted_simplified(q:ℝ){u:ℝ}(hu:0<u)(U DU DDU:ℂ):
    weighted q u U DU DDU=rad q u U DU DDU-(2*Bd q u/u:ℝ)*U:=by
  unfold weighted rad
  push_cast;field_simp [ofReal_ne_zero.mpr hu.ne'];ring
def firstRaw(q k α u:ℝ)(ω Φ DΦ DDΦ Ψ:ℂ):ℂ:=
  ω^2/(B q u:ℂ)*Φ+rad q u Φ DΦ DDΦ-
    (k^2-8*Real.sqrt 3*α*q*k*u^2:ℝ)*Φ-(2*q*u^2:ℝ)*Ψ
def secondRaw(q k u:ℝ)(ω Ψ ξ Dξ DDξ:ℂ):ℂ:=
  ω^2/(B q u:ℂ)*ξ+weighted q u ξ Dξ DDξ-(k^2:ℝ)*Ψ
def first(q k α u:ℝ)(ω Φ DΦ DDΦ ξ:ℂ):ℂ:=
  ω^2/(B q u:ℂ)*Φ+rad q u Φ DΦ DDΦ-
    (k^2-8*Real.sqrt 3*α*q*k*u^2+12*q^2*u^4:ℝ)*Φ-(2*q*u^2:ℝ)*ξ
def second(q k u:ℝ)(ω Φ ξ Dξ DDξ:ℂ):ℂ:=
  ω^2/(B q u:ℂ)*ξ+rad q u ξ Dξ DDξ-
    (k^2-8*(1+q^2)*u^2+12*q^2*u^4:ℝ)*ξ-(6*q*k^2*u^2:ℝ)*Φ
theorem literal_reduction(q k α:ℝ){u:ℝ}(hu:0<u)(ω Φ DΦ DDΦ ξ Dξ DDξ:ℂ):
    firstRaw q k α u ω Φ DΦ DDΦ (ξ+(6*q*u^2:ℝ)*Φ)=first q k α u ω Φ DΦ DDΦ ξ ∧
    secondRaw q k u ω (ξ+(6*q*u^2:ℝ)*Φ) ξ Dξ DDξ=second q k u ω Φ ξ Dξ DDξ:=by
  refine ⟨?_,?_⟩
  · unfold firstRaw first;push_cast;ring
  · unfold secondRaw second
    rw [weighted_simplified q hu]
    unfold Bd;push_cast;field_simp [ofReal_ne_zero.mpr hu.ne'];ring
#print axioms weighted_actual
#print axioms literal_reduction
end AdS5CFT4.Gauge.RNHelicalExterior
