import AdS5CFT4.Moduli.ShapePlaneGram
import AdS5CFT4.Gauge.DirectStressDictionary
/-! The static RT-Jacobi operator in AdS₅ and its true separated
boundary response. Coincidence with the dimensionally reduced shear
operator is *derived from the graph Hessian*, not a shared CFT ansatz. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Filter Set MeasureTheory AdS5CFT4.Gauge AdS5CFT4.Gauge.ShearPlane
open scoped Topology
def current(L G z:ℝ)(p:V)(i:Fin 3):ℝ:=measuredSlope L G z p (Pi.single i 1)
theorem dot_unit(u:V)(i:Fin 3):dot u (Pi.single i 1)=u i:=by
  unfold dot;simp [Pi.single_apply]
theorem measured_current {L z:ℝ}(lp:0<L)(zp:0<z)(G:ℝ)(u:V)(i:Fin 3):
    HasDerivAt (fun t=>current L G z (path 0 u t) i) (factor L G z*u i) 0:=by
  simpa only [current,dot_unit] using hessian lp zp G u (Pi.single i 1)
theorem radial_weight {G z:ℝ}(g:G≠0)(zp:0<z)(L:ℝ):
    HasDerivAt (factor L G) (-(3/z)*factor L G z) z:=by
  apply ((hasDerivAt_const z (L^3)).div (((hasDerivAt_id z).pow 3).const_mul (4*G)) (by dsimp;exact mul_ne_zero (mul_ne_zero (by norm_num) g) (pow_ne_zero _ zp.ne'))).congr_deriv
  unfold factor;dsimp;field_simp [g,zp.ne'] <;> ring
/-- Divergence of the three *measured* linearized area currents with
common coefficient L³/(4Gz³); only z differentiates that coefficient. -/
def jacobi(L G z uz uzz u11 u22:ℝ):ℝ:=deriv (factor L G) z*uz+factor L G z*(uzz+u11+u22)
theorem actual_kernel {G z:ℝ}(g:G≠0)(zp:0<z)(L t u:ℝ):
    jacobi L G z (deriv (fun w=>K w t u) z) (deriv (deriv (fun w=>K w t u)) z)
      (deriv (deriv (fun w=>K z w u)) t) (deriv (deriv (fun w=>K z t w)) u)=0:=by
  rw [jacobi,(radial_weight g zp L).deriv];linear_combination (factor L G z)*kernel_einstein zp t u
def lift(f:ℝ×ℝ→ℝ)(z:ℝ)(p:ℝ×ℝ):ℝ:=∫y:ℝ×ℝ,K z y.1 y.2*f (p-y)
theorem genuine_trace {f:ℝ×ℝ→ℝ}(c:Continuous f){M:ℝ}(b:∀y,|f y|≤M)(p:ℝ×ℝ):
    Tendsto (fun z=>lift f z p) (𝓝[>] 0) (𝓝 (f p)):=by
  have j:=dirichlet (f:=fun y=>f (p-y)) (c.comp (continuous_const.sub continuous_id)) (fun y=>b (p-y))
  simpa [lift] using j
/-- Outward at the lower cutoff is minus the z current; this sign makes
the nonlocal spatial entanglement density strictly negative. -/
def shapeNormal(L G z t u:ℝ):ℝ:= -factor L G z*deriv (fun w=>K w t u) z
theorem separated_limit {G:ℝ}(g:G≠0)(L t u:ℝ)(off:0<t^2+u^2):
    Tendsto (fun z=>shapeNormal L G z t u) (𝓝[>] 0) (𝓝 (-(2*L^3)/(π*G*(t^2+u^2)^3))):=by
  have a:=(normal_response t u off).const_mul (-(L^3)/(4*G))
  have b:-(L^3)/(4*G)*(8/(π*(t^2+u^2)^3))= -(2*L^3)/(π*G*(t^2+u^2)^3):=by field_simp [pi_ne_zero,g,off.ne'] <;> ring
  rw [b] at a;apply a.congr';filter_upwards [self_mem_nhdsWithin] with z (zp:0<z);unfold shapeNormal factor;field_simp [g,zp.ne'] <;>ring
theorem TT_shape {L G:ℝ}(lp:0<L)(gp:0<G)(C t u:ℝ)(h:0<t^2+u^2)
    (dic:Tendsto (fun z=>DirectStress.normalGenerating L G z t u) (𝓝[>] 0)
      (𝓝 (∫v:ℝ×ℝ,TT.stressKernel C (position t u v) 1 2 1 2))) (s w:ℝ)(off:0<s^2+w^2):
    Tendsto (fun z=>shapeNormal L G z s w) (𝓝[>] 0) (𝓝 (-(2*π^2/5)*C/(s^2+w^2)^3)):=by
  have c:=DirectStress.identify_CT lp gp C t u h dic
  rw [c];convert separated_limit gp.ne' L s w off using 2 <;> field_simp [pi_ne_zero,gp.ne',off.ne'] <;> ring
#print axioms measured_current
#print axioms actual_kernel
#print axioms genuine_trace
#print axioms TT_shape
end AdS5CFT4.Moduli.Shape
