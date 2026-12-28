import AdS5CFT4.Protected.GiantHHLCubicRead
import AdS5CFT4.Protected.GiantHHLPhaseRecovery
import AdS5CFT4.Protected.GiantHHLHigherTime
/-! Recovery of the original D3 probe at (L,k)=(4,0),(3,1).
The linearized IIB and heavy charge-wavefunction prescription are the
same inputs as the L=2 probe. All angle/time factors here are evaluated
on the same worldvolume, then combined; no Legendre polynomial is input. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL
open Real MeasureTheory
def A4(s c:ℝ):ℝ:=(orbit (fun φ χ α=>linearHarm s c φ χ α*linearHarm s c φ χ α*linearHarm s c φ χ α*linearHarm s c φ χ α)).re
def A4θ(s c:ℝ):ℝ:=(orbit (fun φ χ α=>linearHarm s c φ χ α*linearHarm s c φ χ α*linearHarm s c φ χ α*
 linearHarm (4*(c:ℂ)) (-4*(s:ℂ)) φ χ α)).re
def A3(s c:ℝ):ℝ:=(orbit (fun φ χ α=>phase1 φ*linearHarm s c φ χ α*linearHarm s c φ χ α*linearHarm s c φ χ α)).re
def A3θ(s c:ℝ):ℝ:=(orbit (fun φ χ α=>phase1 φ*linearHarm s c φ χ α*linearHarm s c φ χ α*
 linearHarm (3*(c:ℂ)) (-3*(s:ℂ)) φ χ α)).re
theorem actual_harmonic_derivative (L:ℕ)(θ φ χ α:ℝ):
 HasDerivAt (fun t:ℝ=>(linearHarm (sin t) (cos t) φ χ α)^L)
 ((L:ℂ)*(linearHarm (sin θ) (cos θ) φ χ α)^(L-1)*linearHarm (cos θ) (-sin θ) φ χ α) θ:=by
 have S:HasDerivAt (fun t:ℝ=>(sin t:ℂ)) (cos θ:ℂ) θ :=(hasDerivAt_sin θ).ofReal_comp
 have C:HasDerivAt (fun t:ℝ=>(cos t:ℂ)) (-(sin θ:ℂ)) θ :=by simpa using (hasDerivAt_cos θ).ofReal_comp
 convert (((S.mul_const (cos φ:ℂ)).add (((C.const_mul Complex.I).mul_const (cos χ:ℂ)).mul_const (sin α:ℂ))).pow L) using 1
 · funext t;unfold linearHarm;simp only [Pi.pow_apply,Pi.add_apply] <;> ring
 · unfold linearHarm;simp only [Pi.add_apply,Pi.pow_apply] <;> ring
theorem angular_read4(s c:ℝ):A4 s c=3*s^4/8-3*s^2*c^2/4+c^4/8 ∧
 A4θ s c=3*s^3*c-2*s*c^3:=by
 simp only [A4,A4θ,orbit_four]
 constructor <;> push_cast <;> simp [Complex.div_re] <;> ring
theorem angular_read3(s c:ℝ):A3 s c=3*s*(s^2-c^2)/8 ∧
 A3θ s c=3*c*(5*s^2-c^2)/8:=by
 simp only [A3,A3θ,orbit_three_phase]
 constructor <;> push_cast <;> simp [Complex.div_re] <;>ring
def source(L N:ℝ):ℝ:=(L+1)/(4*N*sqrt L)
def higherDensity (L N s c A dA K D:ℝ):ℝ:=
 dbiRate L s (source L N*K) (source L N*D)*A-8*c*s*(source L N*K)*dA
def probe4 (N s c:ℝ):ℝ:= -N/2*c^2*∫t,higherDensity 4 N s c (A4 s c) (A4θ s c) (Time.k4 t) (Time.dd4 t)
def probe3 (N s c:ℝ):ℝ:= -N/2*c^2*∫t,exp t*higherDensity 3 N s c (A3 s c) (A3θ s c) (Time.k3 t) (Time.dd3 t)
lemma density_split (L N s c A dA K D:ℝ):higherDensity L N s c A dA K D=
 (4/(L+1)*source L N*A)*D+
 ((6*L-8*L*s^2-2*L*(L-1)/(L+1))*source L N*A-8*c*s*source L N*dA)*K:=by unfold higherDensity dbiRate;ring
theorem worldvolume4(N s c:ℝ)(hN:0<N)(hs:s^2+c^2=1):
 probe4 N s c=c^2*(3*s^2-1):=by
 unfold probe4;simp_rw [density_split]
 rw [integral_add (Time.dd4_integrable.const_mul _) (Time.k4_integrable.const_mul _),integral_const_mul,integral_const_mul,
  Time.integrated4.1,Time.integrated4.2,(angular_read4 s c).1,(angular_read4 s c).2]
 unfold source
 have hs':c^2=1-s^2:=by linarith
 rw [show sqrt (4:ℝ)=2 by norm_num]
 field_simp [hN.ne'] <;>ring_nf <;>nlinarith [congrArg (fun t:ℝ=>t*s^2) hs,congrArg (fun t:ℝ=>t*s^4) hs,congrArg (fun t:ℝ=>t*c^2) hs,congrArg (fun t:ℝ=>t*c^4) hs,congrArg (fun t:ℝ=>t*s^2*c^2) hs]
theorem worldvolume3(N s c:ℝ)(hN:0<N)(hs:s^2+c^2=1):
 probe3 N s c=sqrt 3*c^2*s:=by
 unfold probe3;simp_rw [density_split]
 let A:=4/(3+1)*source 3 N*A3 s c
 let B:=(6*3-8*3*s^2-2*3*(3-1)/(3+1))*source 3 N*A3 s c-8*c*s*source 3 N*A3θ s c
 have e:(fun t:ℝ=>exp t*(A*Time.dd3 t+B*Time.k3 t))=fun t=>A*(exp t*Time.dd3 t)+B*(exp t*Time.k3 t):=by funext;ring
 change _*(∫t,exp t*(A*Time.dd3 t+B*Time.k3 t))=_
 rw [e,integral_add (Time.time3dd_integrable.const_mul _) (Time.time3_integrable.const_mul _),integral_const_mul,integral_const_mul,Time.integrated3.1,Time.integrated3.2]
 unfold A B source
 rw [(angular_read3 s c).1,(angular_read3 s c).2]
 have h3:sqrt (3:ℝ)^2=3:=sq_sqrt (by norm_num)
 field_simp [hN.ne',(sqrt_pos.mpr (by norm_num:0<(3:ℝ))).ne']
 ring_nf
 nlinarith [congrArg (fun t:ℝ=>t*s*c^2) hs,congrArg (fun t:ℝ=>t*s^3*c^2) hs,
   congrArg (fun t:ℝ=>t*s*c^4) hs,congrArg (fun t:ℝ=>t*s*c^2) h3]
end AdS5CFT4.Protected.GiantHHL
#print axioms AdS5CFT4.Protected.GiantHHL.worldvolume4
#print axioms AdS5CFT4.Protected.GiantHHL.worldvolume3
