import AdS5CFT4.Gauge.IIBUniversalEinstein
/-! Pure-gravity five-dimensional EOM and the self-dual pseudo-action
caution. The actual product scalar curvature and its trace are
derived from the true Ricci. The canonical RR five-form has zero
norm but nonzero energy tensor: substituting self-duality into the
ten-dimensional pseudo-action before variation would leave the
wrong internal curvature contribution +20/L², not the correct
Einstein cosmological term +12/L². The standard EH variation is
the external geometric input, the numbers and EOM equivalence
below use actual five-dimensional trace and the independently
checked consistent-product equation, not a fitted potential. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct
open Matrix Real
open scoped BigOperators
set_option maxRecDepth 3000
open AdS5CFT4.Moduli.IIB.RR

theorem scalar_as_trace(P:Patch)(x:X):scalar P x=((P.g x)⁻¹*Matrix.of (ricci P x)).trace:=by
  simp [scalar,Matrix.trace,Matrix.diag,Matrix.mul_apply]

theorem trace_scaled_metric(P:Patch)(x:X)(hx:x∈P.U)(c:ℝ):
    ((P.g x)⁻¹*(c•P.g x)).trace=5*c:=by
  rw [Matrix.mul_smul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (P.nonsingular _ hx))]
  simp [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] <;>ring

theorem scalar_Einstein(P:Patch)(x:X)(hx:x∈P.U)(c:ℝ)(h:Matrix.of (ricci P x)=c•P.g x):
    scalar P x=5*c:=by
  rw [scalar_as_trace,h,trace_scaled_metric P x hx]

def fiveEinsteinEquation(P:Patch)(x:X)(L:ℝ):Prop:=
  Matrix.of (ricci P x)=(scalar P x/2+6/L^2:ℝ)•P.g x

theorem five_Einstein_iff(P:Patch)(x:X)(hx:x∈P.U){L:ℝ}(lp:0<L):
    externalEinstein P x L ↔ fiveEinsteinEquation P x L:=by
  unfold externalEinstein fiveEinsteinEquation
  constructor
  · intro h
    have S:=scalar_Einstein P x hx (-(4/L^2)) h
    have C:scalar P x/2+6/L^2=-(4/L^2):=by rw [S];ring
    rw [C]
    exact h
  · intro h
    have Q:=scalar_Einstein P x hx _ h
    have S:scalar P x=-(20/L^2):=by
      field_simp [lp.ne'] at Q ⊢
      linarith
    have C:scalar P x/2+6/L^2=-(4/L^2):=by rw [S];ring
    change Matrix.of (ricci P x)=(-(4/L^2):ℝ)•P.g x
    rw [h,C]

theorem internal_scalar(P:Patch)(x:X)(hx:x∈P.U){L:ℝ}(lp:0<L)
    (S:internalEinstein P x L):scalar P x=20/L^2:=by
  unfold internalEinstein at S
  rw [scalar_Einstein P x hx _ S]
  ring

theorem pseudoaction_internal_mismatch(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)
    {L:ℝ}(lp:0<L)(sphere:internalEinstein B x.2 L):
    productScalar A B x=scalar A x.1+20/L^2 ∧
    inducedInner (F5 (4/L)) (F5 (4/L))=0 ∧
    scalar A x.1+20/L^2≠scalar A x.1+12/L^2:=by
  rw [actual_scalar_split A B x ha hb,internal_scalar B x.2 hb lp sphere]
  refine ⟨rfl,flux_null_norm _,?_⟩
  intro h
  field_simp [lp.ne'] at h
  linarith

#print axioms five_Einstein_iff
#print axioms pseudoaction_internal_mismatch
end AdS5CFT4.Gauge.IIBProduct
