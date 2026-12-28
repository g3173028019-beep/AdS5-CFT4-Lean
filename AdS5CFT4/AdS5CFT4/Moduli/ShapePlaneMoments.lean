import AdS5CFT4.Moduli.ShapePlaneJacobi
/-! Exact radial moments of the *regulated*, differentiated RT Poisson
kernel. The constant mode vanishes at every cutoff. The second moment
is a pure power divergence. The disk quartic moment produces the
four-dimensional universal local logarithm. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Filter Set MeasureTheory AdS5CFT4.Gauge.ShearPlane
open scoped Topology
def shell (z r:ℝ):ℝ:=16*r/(z^2+r^2)^3-24*z^2*r/(z^2+r^2)^4
theorem true_shell {z:ℝ}(zp:0<z)(r a b:ℝ)(circ:a^2+b^2=r^2):
    2*π*r*(deriv (fun w=>K w a b) z/z^3)=shell z r:=by
  have h:0<z^2+r^2:=by positivity
  have f:HasDerivAt (fun w:ℝ=>w^2+(a^2+b^2)) (2*z) z:=by simpa using (hasDerivAt_pow 2 z).add_const (a^2+b^2)
  have k:=(((hasDerivAt_pow 4 z).const_mul (2/π)).fun_div (f.fun_pow 3) (by dsimp;rw [circ];positivity)).deriv
  unfold K den;rw [k,circ];unfold shell;field_simp [h.ne',zp.ne',pi_ne_zero] <;> ring
private theorem shell_repr (z r:ℝ):shell z r=16*radial (z^2) 2 r-24*z^2*radial (z^2) 3 r:=by
  simp [shell,radial];ring
theorem shell_int {z:ℝ}(zp:0<z):IntegrableOn (shell z) (Ioi 0):=by
  simp_rw [funext (shell_repr z)];exact ((radial_integrable (sq_pos_of_pos zp) (n:=2) (by decide)).const_mul 16).sub
    ((radial_integrable (sq_pos_of_pos zp) (n:=3) (by decide)).const_mul (24*z^2))
theorem mass_zero {z:ℝ}(zp:0<z):(∫r in Ioi 0,shell z r)=0:=by
  have h:=sq_pos_of_pos zp
  simp_rw [shell_repr];rw [integral_sub ((radial_integrable h (n:=2) (by decide)).const_mul 16)
    ((radial_integrable h (n:=3) (by decide)).const_mul (24*z^2)),integral_const_mul,integral_const_mul,radial_mass h (by decide),radial_mass h (by decide)]
  norm_num;field_simp [zp.ne'] <;> ring
private theorem two_repr {z:ℝ}(zp:0<z)(r:ℝ):shell z r*r^2=
    16*radial (z^2) 1 r-40*z^2*radial (z^2) 2 r+24*z^4*radial (z^2) 3 r:=by
  simp [shell,radial];field_simp [show z^2+r^2≠0 by positivity] <;>ring
theorem second_int {z:ℝ}(zp:0<z):IntegrableOn (fun r=>shell z r*r^2) (Ioi 0):=by
  simp_rw [two_repr zp];have h:=sq_pos_of_pos zp
  exact (((radial_integrable h (n:=1) (by decide)).const_mul 16).sub
    ((radial_integrable h (n:=2) (by decide)).const_mul (40*z^2))).add ((radial_integrable h (n:=3) (by decide)).const_mul (24*z^4))
theorem second_moment {z:ℝ}(zp:0<z):(∫r in Ioi 0,shell z r*r^2)=2/z^2:=by
  have h:=sq_pos_of_pos zp
  have a:=(radial_integrable h (n:=1) (by decide)).const_mul 16
  have b:=(radial_integrable h (n:=2) (by decide)).const_mul (40*z^2)
  have c:=(radial_integrable h (n:=3) (by decide)).const_mul (24*z^4)
  have ab:IntegrableOn (fun r=>16*radial (z^2) 1 r-40*z^2*radial (z^2) 2 r) (Ioi 0):=a.sub b
  simp_rw [two_repr zp];rw [integral_add ab c,integral_sub a b,integral_const_mul,integral_const_mul,integral_const_mul,
    radial_mass h (by decide),radial_mass h (by decide),radial_mass h (by decide)]
  norm_num;field_simp [zp.ne'] <;>ring
def quartPrimitive (z r:ℝ):ℝ:=8*log (z^2+r^2)+28*z^2/(z^2+r^2)-16*z^4/(z^2+r^2)^2+4*z^6/(z^2+r^2)^3
theorem quart_deriv {z:ℝ}(zp:0<z)(r:ℝ):HasDerivAt (quartPrimitive z) (shell z r*r^4) r:=by
  have h:0<z^2+r^2:=by positivity
  have d:HasDerivAt (fun x:ℝ=>z^2+x^2) (2*r) r:=by simpa using (hasDerivAt_pow 2 r).const_add (z^2)
  have k:=((((d.log h.ne').const_mul 8).fun_add ((hasDerivAt_const r (28*z^2)).fun_div d h.ne')).fun_sub
    ((hasDerivAt_const r (16*z^4)).fun_div (d.fun_pow 2) (pow_ne_zero _ h.ne'))).fun_add
    ((hasDerivAt_const r (4*z^6)).fun_div (d.fun_pow 3) (pow_ne_zero _ h.ne'))
  apply k.congr_deriv;dsimp [shell];field_simp [h.ne'] <;>ring
def quartMass(z:ℝ):ℝ:=∫r in (0:ℝ)..1,shell z r*r^4
theorem quart_exact {z:ℝ}(zp:0<z):quartMass z= -16*log z + (quartPrimitive z 1-16):=by
  have c:Continuous (fun r:ℝ=>shell z r*r^4):=by unfold shell;fun_prop (disch:= first | positivity | intro x; positivity)
  rw [quartMass,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>quart_deriv zp r) (c.intervalIntegrable _ _)]
  have d:quartPrimitive z 0=16*log z+16:=by
    simp [quartPrimitive,Real.log_pow];field_simp [zp.ne'] <;>ring
  rw [d];ring
theorem quart_log:Tendsto (fun z=>quartMass z/(-log z)) (𝓝[>] 0) (𝓝 16):=by
  have c:ContinuousAt (fun z=>quartPrimitive z 1-16) 0:=by unfold quartPrimitive;fun_prop (disch:=norm_num)
  have k:=(c.tendsto.mono_left nhdsWithin_le_nhds).div_atTop (tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero)
  have j:=(tendsto_const_nhds (x:=(16:ℝ))).add k
  simp only [add_zero] at j
  apply j.congr';filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with z (zp:0<z) (lt:z<1)
  rw [quart_exact zp];field_simp [(log_neg zp lt).ne] <;>ring
#print axioms true_shell
#print axioms mass_zero
#print axioms second_moment
#print axioms quart_log
end AdS5CFT4.Moduli.Shape
