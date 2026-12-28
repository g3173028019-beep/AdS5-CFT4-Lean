import AdS5CFT4.Gauge.STULongUVGlobalPhysical
import AdS5CFT4.Gauge.STULongGaugeInvariant
/-! The genuine gauge-invariant physical radial reads in the
actual UV coordinates. They are not chosen by comparison to
a response matrix: use the already verified original Lie
shifts and metric/scalar/dual axion gauge invariants. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
def longOfState(a:State15):LongValue where
  tt:=a 0
  tz:=a 1
  zz:=a 2
  φ:=a 3
  ξ:=![a 5,a 7,-a 5-a 7]
  ψ:=![a 9,a 11,a 13]
def uvFixT(J:HorCoeff)(t:ℂ)(a:State15):ℂ:=a 0-J.α/J.Bp*t^2*a 3
def uvFixZ(J:HorCoeff)(t:ℂ)(a:State15):ℂ:=a 2-J.γ/J.Bp*t^2*a 3
def uvSound(J:HorCoeff)(t s p:ℂ)(a:State15):ℂ:=
    -(J.A/J.C)*p^2*uvFixT J t a+s^2*uvFixZ J t a-2*s*p*a 1/J.C
def uvScalar(J:HorCoeff)(a:State15)(i:N):ℂ:=
  (longOfState a).ξ i-J.xp i/J.Bp*a 3
def uvAxion(J:HorCoeff)(t p:ℂ)(a:State15)(i:N):ℂ:=
  (longOfState a).ψ i-J.q i/(2*p)*uvFixZ J t a
theorem actual_uv_fixT(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t:ℂ)(tn:t≠0)
    (a:State15)(hb:P.Bp≠0):
    uvFixT (uvFromStatic M B P L Lq t) t a=
      fixT M B P (longOfState (uvHatToStatic t a)):=by
  norm_num [uvFixT,uvFromStatic,fixT,longOfState,uvHatToStatic,uvToStatic,uvWeight,radialAlpha]
  push_cast
  field_simp [tn,ofReal_ne_zero.mpr hb,ofReal_ne_zero.mpr M.Apos.ne'] <;>ring
theorem actual_uv_fixZ(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t:ℂ)(tn:t≠0)
    (a:State15)(hb:P.Bp≠0):
    uvFixZ (uvFromStatic M B P L Lq t) t a=
      fixZ M B P (longOfState (uvHatToStatic t a)):=by
  norm_num [uvFixZ,uvFromStatic,fixZ,longOfState,uvHatToStatic,uvToStatic,uvWeight,radialGamma]
  push_cast
  field_simp [tn,ofReal_ne_zero.mpr hb,ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem actual_uv_sound_read(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t s k:ℂ)(tn:t≠0)
    (a:State15)(hb:P.Bp≠0):
    uvSound (uvFromStatic M B P L Lq t) t s (Complex.I*k) a=
      -metricInvariant M B P s k (longOfState (uvHatToStatic t a))/(M.C:ℂ):=by
  unfold uvSound metricInvariant
  rw [actual_uv_fixT _ _ _ _ _ _ tn _ hb,actual_uv_fixZ _ _ _ _ _ _ tn _ hb]
  norm_num [uvFromStatic,longOfState,uvHatToStatic,uvToStatic,uvWeight]
  field_simp [tn,ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem actual_uv_scalar_read(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t:ℂ)(tn:t≠0)
    (a:State15)(hb:P.Bp≠0)(i:N):
    t^2*uvScalar (uvFromStatic M B P L Lq t) a i=scalarInvariant P (longOfState (uvHatToStatic t a)) i:=by
  fin_cases i <;>norm_num [uvScalar,uvFromStatic,scalarInvariant,longOfState,uvHatToStatic,uvToStatic,uvWeight]
  all_goals push_cast;field_simp [tn,ofReal_ne_zero.mpr hb] <;>ring
theorem actual_uv_axion_read(M:Base)(B:BgJet)(P:RadialMatter)(L:ℝ)(Lq:N→ℝ)(t k:ℂ)(tn:t≠0)
    (a:State15)(hb:P.Bp≠0)(i:N):
    uvAxion (uvFromStatic M B P L Lq t) t (Complex.I*k) a i=
      axionInvariant M B P k (longOfState (uvHatToStatic t a)) i:=by
  unfold uvAxion axionInvariant
  rw [actual_uv_fixZ _ _ _ _ _ _ tn _ hb]
  fin_cases i <;>norm_num [uvFromStatic,longOfState,uvHatToStatic,uvToStatic,uvWeight] <;>ring <;>simp
#print axioms actual_uv_sound_read
#print axioms actual_uv_scalar_read
#print axioms actual_uv_axion_read
end AdS5CFT4.Gauge.STULongDual
