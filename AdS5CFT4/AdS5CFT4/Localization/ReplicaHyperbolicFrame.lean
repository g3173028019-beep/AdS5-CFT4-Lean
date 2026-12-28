import AdS5CFT4.Moduli.D3EuclideanRicci
import Mathlib.Analysis.Calculus.VectorField
/-! # Actual upper-half-space H³ frame for a hyperbolic replica black hole
A unit of AdS radius is used. The H³ directions are z∂ᵢ for the metric
(dz²+dx²+dy²)/z². Their Lie brackets determine the angular correction
to the static connection by the non-coordinate Koszul identity. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ReplicaHyperbolicFrame
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix AdS5CFT4.Moduli.Global
abbrev H := Fin 3 → ℝ
def frame (i : Fin 3) : H →L[ℝ] H := (ContinuousLinearMap.proj 0).smulRight (Pi.single i (1:ℝ))
def pairing (q u v : H) := (∑j,u j*v j)/(q 0)^2
def C (k i j : Fin 3) : ℝ := (if i=0 ∧ k=j then 1 else 0) - (if j=0 ∧ k=i then 1 else 0)
def A (k i j : Fin 3) : ℝ := (if i=j ∧ k=0 then 1 else 0) - (if j=0 ∧ k=i then 1 else 0)
theorem eval_frame (k i : Fin 3) (q : H) : frame i q k=if i=k then q 0 else 0 := by
  by_cases h : i=k <;> simp [frame,Pi.single_apply,h,eq_comm]
theorem actual (q : H) (h : 0<q 0) (i j : Fin 3) :
    pairing q (frame i q) (frame j q)=(if i=j then 1 else 0) ∧
    VectorField.lieBracket ℝ (frame i) (frame j) q = ∑k, C k i j • frame k q := by
  constructor
  · fin_cases i <;>fin_cases j <;>norm_num [pairing,eval_frame,Fin.sum_univ_three,h.ne',pow_two]
  · rw [VectorField.lieBracket,(frame j).fderiv,(frame i).fderiv]
    ext k
    fin_cases i <;>fin_cases j <;>fin_cases k <;>simp [Fin.sum_univ_three,Pi.smul_apply,Pi.sub_apply,eval_frame,C]
def br : Ix→Ix→Ix→ℝ | x k,x i,x j=>C k i j | _,_,_=>0
def ang : Ix→Ix→Ix→ℝ | x k,x i,x j=>A k i j | _,_,_=>0
def metric (f : ℝ→ℝ) (u : ℝ) (a b : Ix) := if a=b then eDiag f u a else 0
def frameTerm (f : ℝ→ℝ) (u : ℝ) (k a b : Ix) := (eDiag f u k)⁻¹/2 *
  (-eDiag f u a*br a b k+eDiag f u b*br b k a+eDiag f u k*br k a b)
theorem koszul {u : ℝ} (u0 : 0<u) (f : ℝ→ℝ) (k a b : Ix) : frameTerm f u k a b=ang k a b := by
  rcases k with (_|_|k) <;>rcases a with (_|_|i) <;>rcases b with (_|_|j) <;>simp [frameTerm,eDiag,br,ang]
  fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [A,C,u0.ne'] <;>field_simp [u0.ne'] <;>ring
/-- All radial/lapse derivatives are unchanged from the actual Euclidean
static calculation. Replace just its round-S³ Koszul coefficient. -/
def Gamma (f : ℝ→ℝ) (u : ℝ) (k a b : Ix) := staticGamma f u k a b-koszulCorrection u (f u) k a b+frameTerm f u k a b
def sym (u f d : ℝ) (k a b : Ix) := staticSym u f d k a b-angular k a b+ang k a b
theorem symbols {f : ℝ→ℝ} {u d : ℝ} (u0 : 0<u) (dF : HasDerivAt f d u) (hp : 0<f u) (k a b : Ix) :
    Gamma f u k a b=sym u (f u) d k a b := by
  rw [Gamma,euclidean_symbols u0 dF hp,koszul_exact u0,koszul u0];rfl
#print axioms actual
#print axioms symbols
end AdS5CFT4.Localization.ReplicaHyperbolicFrame
