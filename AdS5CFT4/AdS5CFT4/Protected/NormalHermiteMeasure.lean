import AdS5CFT4.Protected.AdjointGaussian
import AdS5CFT4.Localization.Hermite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Measured finite-dimensional Wick transform, not formal diagram counting
Each independent real coordinate has variance one. Normal ordering sends powers
to monic probabilists' Hermites *before* the two insertions are paired. This
maps a holomorphic polynomial in independent complex Bargmann coordinates to a
complex-valued polynomial observable on the real measure; it is linear, not
ordinary multiplication of its images. -/
noncomputable section
namespace AdS5CFT4.Protected.WickReal
open AdS5CFT4.Localization MvPolynomial MeasureTheory Finset
open scoped ComplexConjugate Classical

variable {ι : Type*} [Fintype ι]
abbrev realEnsemble (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi (fun _ : ι => stdGaussian)
def h (j:ℕ)(t:ℝ):ℂ:=((hermiteR j).eval t:ℝ)
def pair (n m:ℕ)(t:ℝ):ℂ:=conj (h n t)*h m t
def chaos (d:ι→₀ℕ)(u:ι→ℝ):ℂ:=∏i,h (d i) (u i)
def wick (P:MvPolynomial ι ℂ)(u:ι→ℝ):ℂ:=∑d∈P.support,P.coeff d*chaos d u
def gram (P Q:MvPolynomial ι ℂ):ℂ:=∫u,conj (wick P u)*wick Q u ∂realEnsemble ι

lemma integrable_h (n m:ℕ):Integrable (pair n m) stdGaussian:=by
 have t:=integrable_gaussianPoly (hermiteR n*hermiteR m) 0
 apply t.ofReal.congr
 filter_upwards with x;simp [pair,h]
lemma measured_h (n m:ℕ):(∫t,pair n m t ∂stdGaussian)=
 if n=m then (n.factorial:ℂ) else 0:=by
 simp_rw [pair,h,Complex.conj_ofReal,←Complex.ofReal_mul]
 rw [integral_complex_ofReal]
 have h':=(hermiteGram_zero_source n m)
 simp [hermiteGram,gaussianPoly] at h'
 rw [h'];split <;> simp
lemma factor (d e:ι→₀ℕ)(u:ι→ℝ):conj (chaos d u)*chaos e u=
 ∏i,pair (d i) (e i) (u i):=by
 rw [chaos,chaos,map_prod,←prod_mul_distrib];rfl
lemma integrable_pair (d e:ι→₀ℕ):Integrable (fun u=>conj (chaos d u)*chaos e u) (realEnsemble ι):=by
 simp_rw [factor]
 exact Integrable.fintype_prod_dep (fun i=>integrable_h (d i) (e i))
lemma measured_pair (d e:ι→₀ℕ):(∫u,conj (chaos d u)*chaos e u ∂realEnsemble ι)=
 if d=e then (Gaussian.multiplicity d:ℂ) else 0:=by
 classical
 simp_rw [factor]
 rw [realEnsemble,integral_fintype_prod_eq_prod];simp_rw [measured_h]
 by_cases t:d=e
 · subst e;simp [Gaussian.multiplicity]
 · obtain ⟨i,hi⟩:∃i,d i≠e i:=by by_contra! hh;exact t (Finsupp.ext hh)
   rw [if_neg t];exact prod_eq_zero (mem_univ i) (if_neg hi)
def term (P Q:MvPolynomial ι ℂ)(d e:ι→₀ℕ)(u:ι→ℝ):ℂ:=
 (conj (P.coeff d)*Q.coeff e)*(conj (chaos d u)*chaos e u)
lemma expand (P Q:MvPolynomial ι ℂ)(u:ι→ℝ):conj (wick P u)*wick Q u=
 ∑d∈P.support,∑e∈Q.support,term P Q d e u:=by
 rw [wick,wick,map_sum,Finset.sum_mul];simp_rw [Finset.mul_sum,map_mul]
 exact sum_congr rfl (fun _ _=>sum_congr rfl (fun _ _=>by unfold term;ring))
lemma good (P Q:MvPolynomial ι ℂ)(d e:ι→₀ℕ):Integrable (term P Q d e) (realEnsemble ι):=
 (integrable_pair d e).const_mul _
theorem all_polynomials (P Q:MvPolynomial ι ℂ):gram P Q=Gaussian.inner P Q:=by
 classical
 rw [gram,Gaussian.inner_coeff];simp_rw [expand]
 rw [integral_finsetSum _ (fun d _=>integrable_finsetSum _ (fun e _=>good P Q d e))]
 simp_rw [integral_finsetSum _ (fun e _=>good P Q _ e),term,integral_const_mul,measured_pair]
 apply sum_congr rfl;intro d _
 rw [sum_eq_single d]
 · simp
 · intro e _ ne;simp [Ne.symm ne]
 · intro hn;simp [notMem_support_iff.mp hn]
end AdS5CFT4.Protected.WickReal
#print axioms AdS5CFT4.Protected.WickReal.all_polynomials
