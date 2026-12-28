import AdS5CFT4.Moduli.TrailingKubo
import AdS5CFT4.Moduli.TrailingThermalJet
/-! The reactive ω² coefficient of the real cutoff Green function, not a
fit of its imaginary part. The low-frequency limit is taken at fixed r;
only then is the explicitly specified zero-temperature inertial component
subtracted. This argument does not interchange the two singular limits. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing.Response
open Real Filter Set Volterra Black
open scoped Topology
def bareInertia (T r β:ℝ)(long:Bool):ℝ:=scale long β*T*r/c β
def react (T L H β x:ℝ)(long:Bool)(ω:ℝ):ℂ:=
  (polarized long T L H β ω x-(eta long T L H β:ℂ)*oscillate ω)/(-(ω:ℂ)^2)
theorem fixed_admittance {L H β x:ℝ}(hL:0<L)(hh:0<H)(v:β^2<1)(hx:0<x)(hu:x≤1)(T:ℝ)(long:Bool):
    Tendsto (react T L H β x long) (𝓝[>] (0:ℝ)) (𝓝 ((bareInertia T (rs H β/x-rs H β) β long:ℝ):ℂ)):=by
  let R:=rs H β;let A:=scale long β*radialQ T L R;let K:=A*L^2/(c β*R)
  have rp:0<R:=rs_pos hh v;have cp:=c_pos v
  have pf:Tendsto (fun s:ℂ=>profile 2 s x) (𝓝 0) (𝓝 1):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr;apply squeeze_zero (fun _=>norm_nonneg _) (fun s=>profile_bound 2 s ⟨x,hx.le,hu⟩)
    simpa using (continuous_norm.tendsto (0:ℂ)).const_mul 2
  have Z:=(tendsto_const_nhds (x:=(K:ℂ))).mul (((coeff_small hx hu).div pf (by norm_num)).comp (freq0 L H β))
  have eq:(K:ℂ)*((1/(x:ℂ)-1)/1)=((bareInertia T (R/x-R) β long:ℝ):ℂ):=by
    dsimp [K,A,bareInertia,radialQ,B];push_cast
    field_simp [Complex.ofReal_ne_zero.mpr cp.ne',Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr hx.ne',Complex.ofReal_ne_zero.mpr hL.ne'] <;> ring
  rw [←eq]
  apply Z.congr'
  have E:= (freq0 L H β).norm.eventually (Iio_mem_nhds (by norm_num:‖(0:ℂ)‖<1/4))
  filter_upwards [self_mem_nhdsWithin,E] with ω hω hs
  let s:=sig L H β ω
  have hp:=Complex.ofReal_ne_zero.mpr hω.out.ne'
  have f0:profile 2 s x≠0:=by
    have b:=profile_bound 2 s ⟨x,hx.le,hu⟩;change ‖profile 2 s x-1‖≤_ at b
    intro z;rw [z] at b;norm_num at b;change ‖s‖<1/4 at hs;linarith
  have J:=actual_jet hs hx hu
  change P 2 s x-profile 2 s x=s*coeff s x at J
  have W:oscillate ω*s= -(ω:ℂ)^2*((L^2/(c β*R):ℝ):ℂ):=by
    dsimp [s,sig,R,oscillate];push_cast;linear_combination (norm:=ring_nf) ((ω:ℂ)^2*(L:ℂ)^2/((c β:ℂ)*(rs H β:ℂ)))*Complex.I_sq
  rw [react,polarized,response,actual_momentum hL hh v hx hu hs,eta_value hL hh v]
  change (K:ℂ)*(coeff s x/profile 2 s x)= ((scale long β:ℂ)*((radialQ T L R:ℂ)*oscillate ω*P 2 s x/profile 2 s x)-(A:ℂ)*oscillate ω)/(-(ω:ℂ)^2)
  rw [show (scale long β:ℂ)*((radialQ T L R:ℂ)*oscillate ω*P 2 s x/profile 2 s x)-(A:ℂ)*oscillate ω=
      (A:ℂ)*oscillate ω*((P 2 s x-profile 2 s x)/profile 2 s x) by dsimp [A];push_cast;field_simp [f0] <;> ring,J]
  rw [show (A:ℂ)*oscillate ω*(s*coeff s x/profile 2 s x)=(A:ℂ)*(oscillate ω*s)*(coeff s x/profile 2 s x) by ring,W]
  dsimp [K];push_cast;field_simp [hp] <;> ring
/-- This subtraction is fixed by the independent zero-temperature string:
the r-dependent term is the bare mass T_F r boosted in the relevant direction. -/
theorem thermal_shift (T H β r:ℝ)(long:Bool):
    bareInertia T (r-rs H β) β long-bareInertia T r β long= -bareInertia T (rs H β) β long:=by unfold bareInertia;ring
theorem static_shift {gs α L H r:ℝ}{N:ℕ}(hg:0<gs)(hr:0<r)(hα:0<α)(hL:0<L)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)(long:Bool)(rEnd:ℝ):
    bareInertia (stringTension α) (rEnd-rs H 0) 0 long-bareInertia (stringTension α) rEnd 0 long=
      -sqrt (4*Real.pi*gs*N)*hawkingT L H/2:=by
  rw [thermal_shift];have d:=RetardedString.string_coefficient hg hr hα hL flux
  rw [show sqrt (4*Real.pi*gs*N)=(stringTension α*L^2)*(2*Real.pi) by rw [d];field_simp]
  cases long <;> simp [bareInertia,scale,c,rs,hawkingT] <;> field_simp [hL.ne',Real.pi_ne_zero] <;> ring
#print axioms fixed_admittance
#print axioms static_shift
end AdS5CFT4.Moduli.Trailing.Response
