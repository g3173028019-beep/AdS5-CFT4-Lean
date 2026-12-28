import AdS5CFT4.SUSY.StressShockDictionary
import AdS5CFT4.SUSY.StressLogContinuation
import AdS5CFT4.SUSY.SiklosEinstein
import AdS5CFT4.SUSY.ShockGeodesicKernel

/-! # Ward-normalized boundary shock versus 16πG₅ in the bulk null equation
The Ward OPE is compared to the separately calibrated Einstein–Hilbert
shear two-point coefficient. General scalar external dimensions are
kept, as are the two hypotheses for reading this as a *full* correlator:
dominance and eikonal wave-packet preparation (neither follows here). -/
open Real Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.StressRegge
open AdS5CFT4.Protected.Witten.Graviton ShockH3

theorem newton (D O L G C:ℝ)(h:CTkin L G C):coeff D O C=
    ((16*π*G/L^3:ℝ):ℂ)*Complex.I*D*O:=by
  unfold coeff;unfold CTkin at h;rw [h];push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow];ring

theorem einstein_regge (D O L G C:ℝ)(h:CTkin L G C){r:ℝ}(p:0<r):
    Tendsto (fun s:ℝ↦(s:ℂ)*second D O C r s) (𝓝[>] 0)
      (𝓝 (((16*π*G/L^3:ℝ):ℂ)*Complex.I*D*O*radialQ (cosh r))):=by
  rw [radial_eq p,←newton D O L G C h];exact regge D O C p

/-- Unit-radius bulk coordinate source zT_uu with Einstein coupling
8πG: the −1/2 in R_uu yields 16πG times the H³ source. -/
theorem forced (G x y:ℝ){z:ℝ}(n:0<z)(J:Siklos.Jet)(t:ℝ)
    (p:J.f=z*x)(j:Siklos.op J z=y/z):
    Siklos.ricUU J z+4*x/z=8*π*G*t ↔ -y=16*π*G*z*t:=by
  have H:=Siklos.null_einstein J n.ne';rw [p,j] at H
  have K:z*x/z^2=x/z:=by field_simp [n.ne']
  rw [K] at H
  rw [show 4*x/z=4*(x/z) by ring,H]
  constructor <;>intro e <;>field_simp [n.ne'] at e ⊢ <;>linear_combination e

#print axioms einstein_regge
#print axioms forced
end AdS5CFT4.SUSY.StressRegge
