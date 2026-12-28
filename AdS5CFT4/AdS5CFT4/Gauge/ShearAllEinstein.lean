import AdS5CFT4.Gauge.DirectStressDictionary
import AdS5CFT4.Gauge.ShearOffDiagonal

/-! # All 25 Einstein equations at first order and the exact remaining nonlinear source

For the actual Dirichlet profile with arbitrary amplitude ε, R+4g/L² in
the fixed exponential ansatz is exactly −ε²/2 dK⊗dK on the base directions.
In particular the already normalized graviton solves the full **linearized**
Einstein system, not only its anisotropy projection. At finite amplitude
this very tensor measures the metric backreaction the ansatz leaves out. -/
noncomputable section
namespace AdS5CFT4.Gauge.DirectStress
open Real ShearGeometry ShearPlane

def scaledJet (e z t u : ℝ) : Jet :=
  let P := kernelJet z t u
  ⟨exp (e*K z t u), P.w, P.v, e*P.pt, e*P.pu, e*P.pz, e*P.ptt, e*P.puu, e*P.pzz⟩

/-- The value of the residual is independent of the mixed second jets M,
since these derivatives cancel in this symmetric shear chart. -/
def residual (e z t u : ℝ) (M : Mixed) (j k : I) :=
  rawRicci (scaledJet e z t u) M j k +
    if j=k then 4/z^2*rel (scaledJet e z t u) j else 0

theorem exact_backreaction {z : ℝ} (hz : 0<z) (t u e : ℝ) (M : Mixed) (j k : I) :
    residual e z t u M j k = -(e^2)/2 * ph (kernelJet z t u) j * ph (kernelJet z t u) k := by
  let P := kernelJet z t u
  have h := kernel_einstein hz t u
  have sh : P.ptt+P.puu+P.pzz+3*P.w*P.pz = 0 := by
    dsimp [P,kernelJet]; linear_combination h
  have q : (scaledJet e z t u).ptt+(scaledJet e z t u).puu+(scaledJet e z t u).pzz+
      3*(scaledJet e z t u).w*(scaledJet e z t u).pz=0 := by
    change e*P.ptt+e*P.puu+e*P.pzz+3*P.w*(e*P.pz)=0; linear_combination e*sh
  have hnon : 0<(scaledJet e z t u).b := exp_pos _
  by_cases n : j=k
  · subst k
    simp only [residual,if_pos rfl,diag_recovered _ _ hnon.ne',diag_ric _ hnon,q]
    fin_cases j <;> norm_num [rel,ph,scaledJet,kernelJet] <;> field_simp [hz.ne'] <;> ring
  · simp only [residual,if_neg n,add_zero,offdiag_ric _ _ hnon.ne' _ _ n]
    have phScale (a : I) : ph (scaledJet e z t u) a = e*ph (kernelJet z t u) a := by
      fin_cases a <;> simp [ph,scaledJet]
    rw [phScale,phScale]; ring

theorem full_linearized {z : ℝ} (hz : 0<z) (t u : ℝ) (M : ℝ→Mixed) (j k : I) :
    HasDerivAt (fun e => residual e z t u (M e) j k) 0 0 := by
  simp_rw [exact_backreaction hz]
  apply (((((hasDerivAt_pow 2 (0:ℝ)).neg.div_const 2).mul_const _).mul_const _).congr_deriv)
  norm_num

#print axioms exact_backreaction
#print axioms full_linearized
end AdS5CFT4.Gauge.DirectStress
