import AdS5CFT4.SUSY.PWMMMagnetic
import AdS5CFT4.SUSY.PWMMRadius
/-! Bosonic classical consistent-mode action from the original
four-dimensional conformally coupled trace action, Eq.(4) of
hep-th/0306054. The physical field normalization is 2/gYM²
times the fundamental trace; no canonical field rescaling is
inserted. The actual spatial integration is over the previously
measured unit-quaternion sphere, with its radius Jacobian. -/
noncomputable section
open Matrix BigOperators MeasureTheory
namespace AdS5CFT4.SUSY.PWMM
open AdS4CFT3.OneLoop.Frame AdS5CFT4.Gauge
variable {N:ℕ}
abbrev SIX(N:ℕ):=Fin 6→CMat N
def gradΦ(X:CMat N)(Y:CMat N):CMat N:=(-Complex.I) • bracket X Y
def rawCore(R:ℝ)(A:CMat N)(X V:XYZ N)(Φ W:SIX N)(q:H):ℂ:=
 (∑i:Fin 3,trSq (V i+gradΦ A (form R X q (E R i q))))/2-
 (∑i:Fin 3,∑j:Fin 3,trSq (actualSpatialF R X q i j))/4+
 (∑a:Fin 6,trSq (covV A (W a) (Φ a)))/2-
 (∑i:Fin 3,∑a:Fin 6,trSq (gradΦ (form R X q (E R i q)) (Φ a)))/2-
 ((sc R:ℂ)/12)*(∑a:Fin 6,trSq (Φ a))+
 (∑a:Fin 6,∑b:Fin 6,trSq (bracket (Φ a) (Φ b)))/4
def reducedCore(R:ℝ)(A:CMat N)(X V:XYZ N)(Φ W:SIX N):ℂ:=
 (∑i:Fin 3,trSq (covV A (V i) (X i)))/2-
 (∑i:Fin 3,trSq (magnetic R X i))/2+
 (∑a:Fin 6,trSq (covV A (W a) (Φ a)))/2+
 (∑i:Fin 3,∑a:Fin 6,trSq (bracket (X i) (Φ a)))/2-
 (1/(2*(R:ℂ)^2))*(∑a:Fin 6,trSq (Φ a))+
 (∑a:Fin 6,∑b:Fin 6,trSq (bracket (Φ a) (Φ b)))/4
theorem actual_core(R:ℝ)(hr:0<R)(A:CMat N)(X V:XYZ N)(Φ W:SIX N){q:H}(hq:‖q‖=1):
 rawCore R A X V Φ W q=reducedCore R A X V Φ W:=by
 unfold rawCore reducedCore
 simp_rw [actual_spatial_curvature R hr.ne' X hq,form_component R hr.ne' X _ hq]
 rw [magnetic_energy,scalar_curvature R hr.ne']
 simp only [gradΦ,iSq,Finset.sum_neg_distrib,sub_neg_eq_add,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
 change _=_ 
 have hR:(R:ℂ)≠0:=by exact_mod_cast hr.ne'
 simp_rw [covV]
 field_simp [hR] <;>ring
def μ(R:ℝ):ℂ:=((6/R:ℝ):ℂ)
def planeWaveCore(R:ℝ)(A:CMat N)(X V:XYZ N)(Φ W:SIX N):ℂ:=
 (∑i:Fin 3,trSq (covV A (V i) (X i)))/2+
 (∑a:Fin 6,trSq (covV A (W a) (Φ a)))/2+
 (∑i:Fin 3,∑j:Fin 3,trSq (bracket (X i) (X j)))/4+
 (∑i:Fin 3,∑a:Fin 6,trSq (bracket (X i) (Φ a)))/2+
 (∑a:Fin 6,∑b:Fin 6,trSq (bracket (Φ a) (Φ b)))/4-
 (μ R/3)^2/2*(∑i:Fin 3,trSq (X i))-
 (μ R/6)^2/2*(∑a:Fin 6,trSq (Φ a))+
 Complex.I*μ R*(X 0*bracket (X 1) (X 2)).trace
theorem actual_plane_wave(R:ℝ)(hr:R≠0)(A:CMat N)(X V:XYZ N)(Φ W:SIX N):
 reducedCore R A X V Φ W=planeWaveCore R A X V Φ W:=by
 unfold reducedCore planeWaveCore
 rw [magnetic_expanded,myers_cubic]
 simp only [α,μ,Complex.ofReal_div,Complex.ofReal_ofNat]
 have hR:(R:ℂ)≠0:=by exact_mod_cast hr
 field_simp [hR] <;>ring
def integrated(R g:ℝ)(A:CMat N)(X V:XYZ N)(Φ W:SIX N):ℝ:=
 ∫ q:Moduli.Global.S3,R^3*(2/g^2)*(rawCore R A X V Φ W q.val).re ∂Moduli.Global.area3
def quantumMechCouplingSq(R g:ℝ):ℝ:=g^2/(2*Real.pi^2*R^3)
theorem actual_integrated(R g:ℝ)(hr:0<R)(hg:g≠0)(A:CMat N)(X V:XYZ N)(Φ W:SIX N):
 integrated R g A X V Φ W=
 (2/quantumMechCouplingSq R g)*(planeWaveCore R A X V Φ W).re:=by
 unfold integrated
 have Eq:(fun q:Moduli.Global.S3=>R^3*(2/g^2)*(rawCore R A X V Φ W q.val).re)=
   fun _=>R^3*(2/g^2)*(planeWaveCore R A X V Φ W).re:=by
  funext q
  have hq:‖(q:H)‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using q.property
  rw [actual_core R hr A X V Φ W hq,actual_plane_wave R hr.ne']
 rw [Eq,integral_const,smul_eq_mul,Moduli.Global.unit3_area,quantumMechCouplingSq]
 field_simp [hr.ne',hg,Real.pi_ne_zero] <;>ring
#print axioms actual_core
#print axioms actual_plane_wave
#print axioms actual_integrated
end AdS5CFT4.SUSY.PWMM
