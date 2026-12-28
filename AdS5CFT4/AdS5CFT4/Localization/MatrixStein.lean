import AdS5CFT4.Localization.MassRadius
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! # Coordinate Stein identity for arbitrary Cartan polynomials
All integrals are over independent *background* Gaussians; the matrix
eigenvalue interactions are restored by polynomial Vandermonde factors.
No integration by parts divides by coincident eigenvalue gaps. -/
open MeasureTheory MvPolynomial Finset Real
noncomputable section
namespace AdS5CFT4.Localization.MatrixStein

abbrev Poly (N : ℕ) := MvPolynomial (Fin N) ℝ
def avg {N} (p : Poly N) := ∫ x : cartan N,eval x p ∂gaussianCartan N

theorem mono {N} (a : Fin N →₀ ℕ) (v : ℝ) (x : cartan N) :
    eval x (monomial a v)=v*MassRadius.mon a x := by
  rw [eval_monomial,a.prod_fintype _ (fun j ↦pow_zero (x j))];rfl
theorem integrableP {N} (p : Poly N) : Integrable (fun x : cartan N ↦eval x p) (gaussianCartan N) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a v =>
    simp only [mono]
    exact (show Integrable (MassRadius.mon a) (gaussianCartan N) by simpa using MassRadius.imon a 0).const_mul _
  | add p q hp hq => simpa only [map_add,Pi.add_def] using hp.add hq
theorem avg_add {N} (p q : Poly N) : avg (p+q)=avg p+avg q := by
  simp only [avg,map_add];exact integral_add (integrableP p) (integrableP q)
theorem avg_mono {N} (a : Fin N →₀ ℕ) (v : ℝ) : avg (monomial a v)=v*∏ j,tiltedMoment (a j) 0 := by
  simp_rw [avg,mono,integral_const_mul,MassRadius.base]
theorem gaussian_recur (n : ℕ) : tiltedMoment (1+n) 0=(n:ℝ)*tiltedMoment (n-1) 0 := by
  cases n with
  | zero => simp [tiltedMoment_one]
  | succ k => simpa [Nat.add_comm,Nat.add_left_comm] using tiltedMoment_recurrence k 0

theorem stein {N} (i : Fin N) (p : Poly N) : avg (X i*p)=avg (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb => rw [mul_add,map_add,avg_add,avg_add,ha,hb]
  | monomial a v =>
    rw [X,monomial_mul_monomial,one_mul,pderiv_monomial,avg_mono,avg_mono]
    rw [←prod_erase_mul univ (fun j : Fin N ↦tiltedMoment (((Finsupp.single i 1+a : Fin N →₀ ℕ)) j) 0) (mem_univ i),
      ←prod_erase_mul univ (fun j : Fin N ↦tiltedMoment ((a-Finsupp.single i 1 : Fin N →₀ ℕ) j) 0) (mem_univ i)]
    have E : (∏ j ∈ univ.erase i,tiltedMoment ((Finsupp.single i 1 + a : Fin N →₀ ℕ) j) 0)=
        ∏ j ∈ univ.erase i,tiltedMoment ((a-Finsupp.single i 1 : Fin N →₀ ℕ) j) 0 := by
      apply prod_congr rfl;intro j hj
      have n := (mem_erase.mp hj).1
      simp [Finsupp.single_eq_of_ne n]
    rw [E];simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same,gaussian_recur]
    ring

/-- Attach a real Δ² weight after constructing the background Gaussian
Stein functional. The weight is the exact finite-rank matrix model. -/
def delta (N : ℕ) : Poly N := ∏ i : Fin N,∏ j ∈ Finset.Ioi i,(X j-X i)
def z (N : ℕ) : Poly N := delta N^2
theorem z_eval {N} (x : cartan N) : eval x (z N)=weylWeight x := by
  rw [weylWeight_differences];simp [z,delta]
def W {N} (p : Poly N) := avg (z N*p)/partition N
theorem measured {N} (p : Poly N) : W p=(∫ x : cartan N,eval x p ∂weylMeasure N)/partition N := by
  simp only [W,avg,map_mul,z_eval,integral_weylMeasure]
theorem W_one (N : ℕ) : W (1 : Poly N)=1 := by
  rw [measured];simp only [map_one,MassLinear.measure_one,div_self (partition_pos N).ne']
theorem W_add {N} (a b : Poly N) : W (a+b)=W a+W b := by simp [W,mul_add,avg_add,add_div]
theorem W_Cmul {N} (c : ℝ) (p : Poly N) : W (C c*p)=c*W p := by
  simp only [measured,map_mul,eval_C,integral_const_mul];ring
theorem W_sum {N ι} (s : Finset ι) (p : ι→Poly N) : W (∑ i∈s,p i)=∑ i∈s,W (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W,avg]
  | insert a s h ih => simp [h,W_add,ih]
#print axioms stein
end AdS5CFT4.Localization.MatrixStein
