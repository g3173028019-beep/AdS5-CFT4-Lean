import AdS5CFT4.Protected.GlobalCubicRadialWronskian
/-! Actual endpoint factors of the true global normalizable modes.
After stripping their original scalar factors, derivative numerators
are honest finite polynomials. Both cubic Wronskian fluxes vanish;
the original two-derivative radial density and bare volume product
have continuous integrable extensions, for every Δ_i≥2. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKResonance
open Real Filter Set Polynomial MeasureTheory AdS5CFT4.Moduli.GlobalKG
open AdS4CFT3.GlobalSpectrum (prefactor logPrefactor)
open AdS5CFT4.Protected.GlobalCylinder (angEigen)
open scoped Topology Polynomial Interval

def pol(a:Label)(x:ℝ):ℝ:=(poly a.Δ a.l a.n).eval x
def dp(a:Label)(x:ℝ):ℝ:=x*(1-x)*(poly a.Δ a.l a.n).derivative.eval x+
 (((a.l:ℝ)/2)*(1-x)-(a.Δ/2)*x)*pol a x

def ltotal(a b c:Label):ℝ:=(a.l:ℝ)/2+(b.l:ℝ)/2+(c.l:ℝ)/2
def dtotal(a b c:Label):ℝ:=a.Δ/2+b.Δ/2+c.Δ/2

def weightBase(a b c:Label)(x:ℝ):ℝ:=x^(ltotal a b c)*(1-x)^(dtotal a b c-3)
def fluxPoly(a b c:Label)(x:ℝ):ℝ:=
 (dp a x*pol b x+pol a x*dp b x)*pol c x-pol a x*pol b x*dp c x

def fluxExt(L:ℝ)(a b c:Label)(x:ℝ):ℝ:=
 2*L^3*weightBase a b c x*x*(1-x)*fluxPoly a b c x

def potentialExt(L:ℝ)(a b c:Label)(x:ℝ):ℝ:=
 L^5/2*weightBase a b c x*x*pol a x*pol b x*pol c x

def derivativeExt(L:ℝ)(a b c:Label)(x:ℝ):ℝ:=
 L^3/2*weightBase a b c x*(4*dp a x*dp b x*pol c x+
  (x*(1-x)*frequency a*frequency b+(1-x)*(angEigen a.l+angEigen b.l-angEigen c.l)/2)*
    pol a x*pol b x*pol c x)

lemma actual_wave_read(a:Label)(x:ℝ):wave a x=prefactor a.Δ a.l x*pol a x:=rfl

theorem actual_wave_deriv_numerator(a:Label){x:ℝ}(hx:0<x)(h1:x<1):
 deriv (wave a) x=prefactor a.Δ a.l x*dp a x/(x*(1-x)):=by
 change deriv (mode a.Δ a.l a.n) x=_
 rw [(actual_mode_first a.Δ a.l a.n hx h1).deriv]
 unfold modeD dp pol logPrefactor
 field_simp [hx.ne',(sub_pos.mpr h1).ne'] <;>ring

lemma pref_product(a b c:Label){x:ℝ}(hx:0<x)(h1:x<1):
 prefactor a.Δ a.l x*prefactor b.Δ b.l x*prefactor c.Δ c.l x=
 weightBase a b c x*(1-x)^3:=by
 have Q:0<1-x:=sub_pos.mpr h1
 have Y:(1-x)^(dtotal a b c-3)*(1-x)^3=(1-x)^(dtotal a b c):=by
   rw [←rpow_natCast (1-x) 3,←rpow_add Q]
   congr 1
   push_cast
   ring
 unfold weightBase
 rw [mul_assoc (x^ltotal a b c),Y]
 unfold prefactor ltotal dtotal
 calc _=(x^((a.l:ℝ)/2)*x^((b.l:ℝ)/2)*x^((c.l:ℝ)/2))*
       ((1-x)^(a.Δ/2)*(1-x)^(b.Δ/2)*(1-x)^(c.Δ/2)):=by ring
    _=_:=by rw [←rpow_add hx,←rpow_add hx,←rpow_add Q,←rpow_add Q]

/-- Exact flux extension in the physical metric, not an imposed
vanishing boundary condition. -/
theorem actual_flux_extension {L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)(a b c:Label):
 radialWronskian L a b c x=fluxExt L a b c x:=by
 unfold radialWronskian current fluxExt fluxPoly
 rw [actual_wave_deriv_numerator a hx h1,actual_wave_deriv_numerator b hx h1,actual_wave_deriv_numerator c hx h1,
   radial_current_actual hL hx h1,actual_wave_read,actual_wave_read,actual_wave_read]
 calc _=2*L^3*x/(1-x)^2*(prefactor a.Δ a.l x*prefactor b.Δ b.l x*prefactor c.Δ c.l x)*
    ((dp a x*pol b x+pol a x*dp b x)*pol c x-pol a x*pol b x*dp c x):=by
        field_simp [hx.ne',(sub_pos.mpr h1).ne'] <;>ring
      _=_:=by rw [pref_product a b c hx h1];field_simp [(sub_pos.mpr h1).ne'] <;>ring

theorem physical_potential_extension {L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)(a b c:Label):
 AdS5CFT4.Moduli.GlobalKG.volume L x*productWave a b c x=potentialExt L a b c x:=by
 unfold productWave potentialExt AdS5CFT4.Moduli.GlobalKG.volume
 rw [actual_wave_read,actual_wave_read,actual_wave_read]
 calc _=L^5*x/(2*(1-x)^3)*(prefactor a.Δ a.l x*prefactor b.Δ b.l x*prefactor c.Δ c.l x)*pol a x*pol b x*pol c x:=by ring
      _=_:=by rw [pref_product a b c hx h1];field_simp [(sub_pos.mpr h1).ne'] <;>ring

theorem physical_derivative_extension {L x:ℝ}(hL:0<L)(hx:0<x)(h1:x<1)(a b c:Label):
 derivativeDensity L a b c x=derivativeExt L a b c x:=by
 unfold derivativeDensity productWave derivativeExt
 rw [actual_wave_deriv_numerator a hx h1,actual_wave_deriv_numerator b hx h1,
   radial_current_actual hL hx h1,actual_wave_read,actual_wave_read,actual_wave_read]
 unfold AdS5CFT4.Moduli.GlobalKG.volume inverseDiag
 norm_num
 calc _=L^3/(2*(1-x)^3)*(prefactor a.Δ a.l x*prefactor b.Δ b.l x*prefactor c.Δ c.l x)*
   (4*dp a x*dp b x*pol c x+
    (x*(1-x)*frequency a*frequency b+(1-x)*(angEigen a.l+angEigen b.l-angEigen c.l)/2)*pol a x*pol b x*pol c x):=by
        field_simp [hL.ne',hx.ne',(sub_pos.mpr h1).ne'] <;>ring
      _=_:=by rw [pref_product a b c hx h1];field_simp [(sub_pos.mpr h1).ne'] <;>ring

lemma pol_cont(a:Label):Continuous (pol a):=(poly a.Δ a.l a.n).differentiable.continuous
lemma dp_cont(a:Label):Continuous (dp a):=by
 unfold dp
 have P:Continuous (fun x:ℝ=>(poly a.Δ a.l a.n).derivative.eval x):=(poly a.Δ a.l a.n).derivative.differentiable.continuous
 exact ((continuous_id.mul (continuous_const.sub continuous_id)).mul P).add
   (((continuous_const.mul (continuous_const.sub continuous_id)).sub (continuous_const.mul continuous_id)).mul (pol_cont a))
lemma base_cont(a b c:Label):Continuous (weightBase a b c):=by
 unfold weightBase
 have E:0≤ltotal a b c:=by unfold ltotal;positivity
 have D:0≤dtotal a b c-3:=by unfold dtotal;linarith [a.hp,b.hp,c.hp]
 exact (Real.continuous_rpow_const E).mul ((Real.continuous_rpow_const D).comp (continuous_const.sub continuous_id))
lemma flux_ext_cont(L:ℝ)(a b c:Label):Continuous (fluxExt L a b c):=by
 unfold fluxExt fluxPoly
 exact (((continuous_const.mul (base_cont a b c)).mul continuous_id).mul (continuous_const.sub continuous_id)).mul
  ((((dp_cont a).mul (pol_cont b)).add ((pol_cont a).mul (dp_cont b))).mul (pol_cont c) |>.sub
     (((pol_cont a).mul (pol_cont b)).mul (dp_cont c)))
lemma potential_ext_cont(L:ℝ)(a b c:Label):Continuous (potentialExt L a b c):=by
 unfold potentialExt
 exact ((((continuous_const.mul (base_cont a b c)).mul continuous_id).mul (pol_cont a)).mul (pol_cont b)).mul (pol_cont c)
lemma derivative_ext_cont(L:ℝ)(a b c:Label):Continuous (derivativeExt L a b c):=by
 unfold derivativeExt
 apply Continuous.mul (continuous_const.mul (base_cont a b c))
 apply Continuous.add (((continuous_const.mul (dp_cont a)).mul (dp_cont b)).mul (pol_cont c))
 apply Continuous.mul _ (pol_cont c)
 apply Continuous.mul _ (pol_cont b)
 apply Continuous.mul _ (pol_cont a)
 fun_prop

/-- Both genuine fluxes vanish in the original normalizable fields. -/
theorem flux_at_origin {L:ℝ}(hL:0<L)(a b c:Label):Tendsto (radialWronskian L a b c) (𝓝[>] 0) (𝓝 0):=by
 have H:fluxExt L a b c 0=0:=by simp [fluxExt]
 have E:=((flux_ext_cont L a b c).continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 rw [H] at E
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with x h0 h1
 exact (actual_flux_extension hL h0 h1 a b c).symm

theorem flux_at_boundary {L:ℝ}(hL:0<L)(a b c:Label):Tendsto (radialWronskian L a b c) (𝓝[<] 1) (𝓝 0):=by
 have H:fluxExt L a b c 1=0:=by simp [fluxExt]
 have E:=((flux_ext_cont L a b c).continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
 rw [H] at E
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with x h1 h0
 exact (actual_flux_extension hL h0 h1 a b c).symm

#print axioms actual_wave_deriv_numerator
#print axioms physical_derivative_extension
#print axioms flux_at_origin
#print axioms flux_at_boundary
end AdS5CFT4.Protected.GlobalKKResonance
