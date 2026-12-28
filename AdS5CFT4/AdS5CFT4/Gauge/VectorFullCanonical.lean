import AdS5CFT4.Gauge.VectorFullCharge
import AdS5CFT4.Gauge.MaxwellPhysicalBoundary
/-! Actual helicity-one static radial momentum is
J=−e^(−qT) E=f x³ R_x, not the tensor or Maxwell momentum.
Reuse the previously independently verified abstract positive
canonical work theorem with the true new coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorFull
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior UP)
open AdS5CFT4.Gauge.TensorMomentum (clock clock_d)
open AdS5CFT4.Gauge.MaxwellStatic
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped (workC)
open scoped Topology ComplexConjugate
def canonical(q:ℂ)(U S:ℝ→ℂ)(x:ℝ):UP:=
  (clock (-q) x*U x,-(clock (-q) x*S x))
def aWeight(x:ℝ):ℝ:=1/(x^3*black x)
def bWeight(x:ℝ):ℝ:=x^3/black x
def cWeight(k x:ℝ):ℝ:=x^3*k^2
def Compact(q:ℂ)(k:ℝ)(U S:ℝ→ℂ):Prop:=
  ∀x∈exterior,S x=(x:ℂ)^3*(q*U x-(black x:ℂ)*deriv U x)∧
    HasDerivAt S (-(x:ℂ)^3*(q*deriv U x+(k:ℂ)^2*U x)) x∧
    DifferentiableAt ℝ U x
theorem actual_compact_from_Einstein {q:ℂ}{k:ℝ}{V X:ℝ→ℂ}(O:Original q k V X):
    Compact q k (Q V) (E q k V X):=fun x hx=>actual_original_compact O hx
theorem true_canonical_from_compact {q:ℂ}{k:ℝ}{U S:ℝ→ℂ}(J:Compact q k U S):
    General.Solves aWeight bWeight (cWeight k) q (canonical q U S):=by
  intro x hx
  obtain ⟨E,Jd,D⟩:=J x hx
  have F:=bpos ⟨hx.1.le,hx.2⟩
  have h:((x:ℂ))≠0:=ofReal_ne_zero.mpr hx.1.ne'
  have f:((black x:ℂ))≠0:=ofReal_ne_zero.mpr F.ne'
  have R:HasDerivAt (fun x=>clock (-q) x*U x)
    ((aWeight x:ℂ)*(-(clock (-q) x*S x))) x:=by
    apply ((clock_d (-q) hx).mul D.hasDerivAt).congr_deriv
    unfold aWeight
    rw [E]
    push_cast
    field_simp [h,f];ring
  have P:HasDerivAt (fun x=> -(clock (-q) x*S x))
    (((bWeight x:ℂ)*q^2+(cWeight k x:ℂ))*(clock (-q) x*U x)) x:=by
    apply (((clock_d (-q) hx).mul Jd).neg).congr_deriv
    unfold bWeight cWeight
    rw [E]
    push_cast
    field_simp [f];ring
  exact R.prodMk P
theorem actual_canonical_from_Einstein {q:ℂ}{k:ℝ}{V X:ℝ→ℂ}(O:Original q k V X):
    General.Solves aWeight bWeight (cWeight k) q (canonical q (Q V) (E q k V X)):=
  true_canonical_from_compact (actual_compact_from_Einstein O)
theorem actual_vector_weight_pos {x:ℝ}(hx:x∈exterior)(k:ℝ):
    0<aWeight x∧0<bWeight x∧0≤cWeight k x:=by
  have F:=bpos ⟨hx.1.le,hx.2⟩
  unfold aWeight bWeight cWeight
  exact ⟨one_div_pos.mpr (mul_pos (pow_pos hx.1 _) F),div_pos (pow_pos hx.1 _) F,mul_nonneg (pow_nonneg hx.1.le _) (sq_nonneg _)⟩
theorem no_growing_vector {q:ℂ}(hq:0<q.re){k:ℝ}{U S:ℝ→ℂ}(J:Compact q k U S)
    (UV:Tendsto (fun x=>workC (canonical q U S x)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (fun x=>workC (canonical q U S x)) (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀x∈exterior,canonical q U S x=0:=
  General.no_growth hq (true_canonical_from_compact J)
    (fun x p=>(actual_vector_weight_pos p k).1)
    (fun x p=>(actual_vector_weight_pos p k).2.1)
    (fun x p=>(actual_vector_weight_pos p k).2.2) UV IR
theorem actual_vector_real_flux {q:ℂ}(hq:q.re=0){k:ℝ}{U S:ℝ→ℂ}(J:Compact q k U S)
    {x y:ℝ}(hx:x∈exterior)(hy:y∈exterior):
    (workC (canonical q U S x)).im=(workC (canonical q U S y)).im:=
  General.real_flux_constant hq (true_canonical_from_compact J) hx hy
#print axioms actual_canonical_from_Einstein
#print axioms no_growing_vector
#print axioms actual_vector_real_flux
end AdS5CFT4.Gauge.VectorFull
