import AdS5CFT4.Protected.GiantHHLTime
import AdS5CFT4.Protected.GiantHHLAngles
import AdS5CFT4.Protected.GiantHHLVariation

/-! # The diagonal sphere giant's dimension-two probe, including both zero modes
The linearized IIB solution and the sphere charge-eigenstate prescription
are explicit inputs: average the time origin over ℝ and the phase over U(1).
For equal heavy charges the boundary wavefunction contributes unit weight.
The accepted external source normalization here is the one for the
R-symmetry-tensor-stripped coefficient, not a choice of real 20′ component. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL
open MeasureTheory Real
def light (s c:ℝ):ℝ:=(orbit (fun φ χ α=>linearHarm s c φ χ α*linearHarm s c φ χ α)).re
def lightθ (s c:ℝ):ℝ:=(orbit (fun φ χ α=>
 linearHarm s c φ χ α*linearHarm (2*(c:ℂ)) (-2*(s:ℂ)) φ χ α)).re
theorem harmonic_derivative (θ φ χ α:ℝ):HasDerivAt
 (fun t:ℝ=>(linearHarm (sin t) (cos t) φ χ α)^2)
 (linearHarm (sin θ) (cos θ) φ χ α*linearHarm (2*(cos θ:ℂ)) (-2*(sin θ:ℂ)) φ χ α) θ:=by
 have S:HasDerivAt (fun t:ℝ=>(sin t:ℂ)) (cos θ:ℂ) θ :=(hasDerivAt_sin θ).ofReal_comp
 have C:HasDerivAt (fun t:ℝ=>(cos t:ℂ)) (-(sin θ:ℂ)) θ :=by simpa using (hasDerivAt_cos θ).ofReal_comp
 have A:=((S.mul_const (cos φ:ℂ)).add (((C.const_mul Complex.I).mul_const (cos χ:ℂ)).mul_const (sin α:ℂ))).pow 2
 convert A using 1
 · funext t;unfold linearHarm;simp only [Pi.pow_apply,Pi.add_apply] <;> ring
 · unfold linearHarm;simp only [Pi.add_apply,Pi.pow_apply] <;> ring
theorem angular_reads(s c:ℝ):light s c=s^2/2-c^2/4 ∧ lightθ s c=3*s*c/2:=by
 simp only [light,lightθ,orbit_bilinear]
 constructor <;> rw_mod_cast [] <;> simp [Complex.div_re] <;> ring
/-- The unit single-trace source in the tensor-stripped conventions;
L=2 in the global cylinder bulk-to-boundary normalization. -/
def source₂ (N:ℝ):ℝ:=3/(4*N*sqrt 2)
/-- The normalized, wrapped DBI and oriented WZ terms, after the unit-volume
Hopf and phase integrations computed independently above. -/
def density₂ (N s c t:ℝ):ℝ:=dbiRate 2 s (source₂ N*Time.k t) (source₂ N*Time.dd t)*light s c
 -8*c*s*(source₂ N*Time.k t)*lightθ s c
def probe₂ (N s c:ℝ):ℝ:= -N/2*c^2*∫t,density₂ N s c t
lemma density₂_read {s c:ℝ} (h:s^2+c^2=1)(N t:ℝ):density₂ N s c t=
 (4/3*source₂ N*light s c)*Time.dd t+(-(8/3)*source₂ N)*Time.k t:=by
 have h₁:=angular_reads s c
 simp only [density₂,dbiRate,h₁.1,h₁.2]
 rw [show c^2=1-s^2 by linarith]
 linear_combination (norm:=ring_nf) -(12*(source₂ N)*Time.k t*s^2)*h
theorem worldvolume₂ {s c:ℝ}(h:s^2+c^2=1)(N:ℝ)(hN:0<N):
 probe₂ N s c=sqrt 2*c^2:=by
 unfold probe₂;simp_rw [density₂_read h]
 rw [integral_add (Time.integrable_dd.const_mul _) (Time.integrable_k.const_mul _),
   integral_const_mul,integral_const_mul,Time.integrated.1,Time.integrated.2]
 unfold source₂
 field_simp [hN.ne',(show sqrt 2≠0 by positivity)]
 nlinarith only [congrArg (fun u:ℝ=>u*c^2) (Real.sq_sqrt (show 0≤(2:ℝ) by norm_num))]
end AdS5CFT4.Protected.GiantHHL
#print axioms AdS5CFT4.Protected.GiantHHL.harmonic_derivative
#print axioms AdS5CFT4.Protected.GiantHHL.worldvolume₂
