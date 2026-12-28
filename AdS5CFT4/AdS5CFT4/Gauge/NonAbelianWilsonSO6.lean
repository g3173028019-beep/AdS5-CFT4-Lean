import AdS5CFT4.Gauge.NonAbelianWilsonGauge
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Matrix

/-! Actual finite six-dimensional real rotation matrices (SO(6)
R-symmetry fundamental representation). The path algebra is the
actual matrix product; skew connection yields genuine orthogonality
and determinant +1 along each continuous interval. The boundary
vector is transported by literal matrix multiplication, not an
abstract phase model. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonAbelianWilson
open Set Filter Matrix
open scoped Matrix.Norms.Operator Topology
abbrev M:=Matrix (Fin 6) (Fin 6) ℝ
abbrev Vec6:=Fin 6→ℝ

def transCLM:M→L[ℝ]M:=(Matrix.transposeLinearEquiv (Fin 6) (Fin 6) ℝ ℝ).toLinearMap.toContinuousLinearMap

theorem transpose_inverse {B:ℝ→M}(C:Continuous B)(skew:∀s,(B s)ᵀ= -B s)
    {R:ℝ}(hR:0≤R){s:ℝ}(hs:s∈Icc 0 R):
    (U B s)ᵀ=V B s:=by
  have D (t:ℝ)(ht:t∈Icc 0 R):
      HasDerivWithinAt (fun t=>(U B t)ᵀ) (-((U B t)ᵀ*B t)) (Icc 0 R) t:=by
    have H:=transCLM.hasFDerivAt.comp_hasDerivWithinAt t (actual_forward C hR ht)
    change HasDerivWithinAt (fun t=>(U B t)ᵀ) ((B t*U B t)ᵀ) (Icc 0 R) t at H
    simpa [transpose_mul,skew] using H
  exact reverse_unique C hR (W:=fun t=>(U B t)ᵀ) (by rw [(initial B).1,transpose_one]) D hs

theorem actual_SO6_orthogonality {B:ℝ→M}(C:Continuous B)(skew:∀s,(B s)ᵀ= -B s)
    {R:ℝ}(hR:0≤R){s:ℝ}(hs:s∈Icc 0 R):
    (U B s)ᵀ*U B s=1 ∧ U B s*(U B s)ᵀ=1:=by
  rw [transpose_inverse C skew hR hs]
  exact actual_inverse C hR hs

theorem actual_SO6_det {B:ℝ→M}(C:Continuous B)(skew:∀s,(B s)ᵀ= -B s)
    {R:ℝ}(hR:0≤R){s:ℝ}(hs:s∈Icc 0 R): (U B s).det=1:=by
  have H (t:ℝ)(ht:t∈Icc 0 R):((U B t).det)^2=1:=by
    have J:=congrArg Matrix.det (actual_SO6_orthogonality C skew hR ht).1
    simpa [Matrix.det_mul,Matrix.det_transpose,pow_two] using J
  have J:=H s hs
  by_contra e
  have Q:((U B s).det-1)*((U B s).det+1)=0:=by nlinarith
  have neg:(U B s).det= -1:=by
    rcases mul_eq_zero.mp Q with p|p
    · exact (e (sub_eq_zero.mp p)).elim
    · linarith
  have Cd:Continuous (fun X:M=>X.det):=by fun_prop
  have cont:ContinuousOn (fun t=>(U B t).det) (Icc 0 s):=
    Cd.comp_continuousOn ((actual_forward_cont C hR).mono (Icc_subset_Icc le_rfl hs.2))
  have base:(U B 0).det=1:=by rw [(initial B).1,Matrix.det_one]
  obtain ⟨z,hz,hz0⟩:=intermediate_value_Icc' hs.1 cont
    (show (0:ℝ)∈Icc ((U B s).det) ((U B 0).det) from by rw [neg,base];norm_num)
  have E:=H z ⟨hz.1,hz.2.trans hs.2⟩
  change (U B z).det=0 at hz0
  rw [hz0] at E
  norm_num at E

def dressedVector (B:ℝ→M)(s:ℝ)(ψ:Vec6):Vec6:=(V B s)*ᵥψ

theorem actual_vector_boundary {B g gi dg:ℝ→M}(CB:Continuous B)(Cg:Continuous g)
    (Ci:Continuous gi)(Cd:Continuous dg)(Dg:∀s,HasDerivAt g (dg s) s)
    {R:ℝ}(hR:0≤R)
    (I:∀s∈Icc 0 R,g s*gi s=1 ∧ gi s*g s=1){s:ℝ}(hs:s∈Icc 0 R)(ψ:Vec6):
    dressedVector (transform B g gi dg) s (g s*ᵥψ)=g 0*ᵥdressedVector B s ψ:=by
  rw [dressedVector,reverse_covariance CB Cg Ci Cd Dg hR I hs,Matrix.mulVec_mulVec]
  rw [mul_assoc, (I s hs).2,mul_one]
  rw [←Matrix.mulVec_mulVec]
  rfl

theorem actual_small_gauge {B g gi dg:ℝ→M}(CB:Continuous B)(Cg:Continuous g)
    (Ci:Continuous gi)(Cd:Continuous dg)(Dg:∀s,HasDerivAt g (dg s) s)
    {R:ℝ}(hR:0≤R)(I:∀s∈Icc 0 R,g s*gi s=1 ∧ gi s*g s=1)
    (h0:g 0=1){s:ℝ}(hs:s∈Icc 0 R)(ψ:Vec6):
    dressedVector (transform B g gi dg) s (g s*ᵥψ)=dressedVector B s ψ:=by
  rw [actual_vector_boundary CB Cg Ci Cd Dg hR I hs,h0,one_mulVec]

#print axioms actual_SO6_orthogonality
#print axioms actual_SO6_det
#print axioms actual_vector_boundary
#print axioms actual_small_gauge
end AdS5CFT4.Gauge.NonAbelianWilson
