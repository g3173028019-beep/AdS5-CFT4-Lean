import AdS5CFT4.Perturbative.OneLoopPositive
import AdS5CFT4.Localization.BetaSuperpotential
/-! # Real-beta holomorphic F-term color vertex

Convention q=e^(-2πiβ) in the actual superpotential XY Z-q XZY.
The positive, normal-ordered unprojected two-matrix F-term contraction
specified by that quartic vertex is computed exactly. Its leading planar
one-loop coefficient λ/(8π²) is a physical perturbative input. In SU(N)
the traceless auxiliary projection, double-trace terms and conformal
coupling tuning must not be discarded in a purported finite-N theorem.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Beta
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.Gaussian (inner inner_coeff)
open BargmannTransport
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def field (q : ℂ) : Mat ι (Pol ι ℂ) :=
  (letter false : Mat ι (Pol ι ℂ)) * letter true - (C q : Pol ι ℂ) • (letter true * letter false)

def lower (q : ℂ) (i j : ι) (p : Pol ι ℂ) : Pol ι ℂ :=
  ∑ k, (part true j k (part false k i p) -
    C (conj q) * part false j k (part true k i p))

def vertex (q : ℂ) (p : Pol ι ℂ) : Pol ι ℂ :=
  ∑ i, ∑ j, field q i j * lower q i j p

def values (A B : Mat ι ℂ) : Coord ι → ℂ :=
  fun c => if c.1 then B c.2.1 c.2.2 else A c.2.1 c.2.2

theorem field_is_FZ (q : ℂ) (A B : Mat ι ℂ) :
    (field (ι:=ι) q).map (eval (values A B)) =
      AdS5CFT4.Localization.BetaSuperpotential.FZ q A B := by
  ext i j
  simp [field, AdS5CFT4.Localization.BetaSuperpotential.FZ,
    Matrix.sub_apply,Matrix.mul_apply, Matrix.smul_apply,smul_eq_mul,
    letter,values]

private theorem scalar_left (q : ℂ) (p r : Pol ι ℂ) :
    inner (C q * p) r = conj q * inner p r := by
  unfold AdS5CFT4.Protected.Gaussian.inner
  simp only [map_mul,eval_C]
  rw [←MeasureTheory.integral_const_mul]
  congr 1
  funext x
  ring

private theorem scalar_right (q : ℂ) (p r : Pol ι ℂ) :
    inner p (C q * r) = q * inner p r := by
  rw [←inner_conj (C q*r) p,scalar_left,map_mul,inner_conj]
  simp

theorem field_adjoint (q : ℂ) (i j : ι) (p r : Pol ι ℂ) :
    inner (field q i j * p) r = inner p (lower q i j r) := by
  simp only [field,Matrix.sub_apply, Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply, sub_mul,mul_assoc,Finset.sum_mul,BargmannTransport.inner_sub_left,
    inner_sum_left,scalar_left,letter,actual_adjoint,lower,part,
    inner_sum_right,BargmannTransport.inner_sub_right,scalar_right,Finset.sum_sub_distrib,
    Finset.mul_sum]

theorem actual_positive_gram (q : ℂ) (p r : Pol ι ℂ) :
    inner (vertex q p) r = ∑ i, ∑ j, inner (lower q i j p) (lower q i j r) := by
  simp only [vertex,inner_sum_left,field_adjoint]

theorem actual_normal_cut (q : ℂ) (w : Word) :
    vertex q (obs w : Pol ι ℂ) =
      (field (ι:=ι) q * ((orderedCuts false true w : Mat ι (Pol ι ℂ))-(C (conj q) : Pol ι ℂ) • orderedCuts true false w)).trace := by
  simp only [vertex,lower,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.sub_apply, Matrix.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
    ←Finset.mul_sum,orderedCuts_entries]

#print axioms field_is_FZ
#print axioms field_adjoint
#print axioms actual_positive_gram
#print axioms actual_normal_cut
end AdS5CFT4.Perturbative.Beta
