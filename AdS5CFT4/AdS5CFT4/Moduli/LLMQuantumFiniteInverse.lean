import AdS5CFT4.Moduli.LLMQuantumRingTomography
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
/-! Unlike coarse-grained macroscopic geometry, the selected finite-rank
single Young occupation is recoverable from its first N independently
measured coherent radial moments. Ascending factorial polynomials are
monic, so their moments determine ordinary power sums triangularly;
use the same finite-supported Newton/Lagrange kernel as the ring inverse.
This concerns exact diagonal single-Young projectors, not arbitrary
superpositions or an informationally complete set of QFT observables. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.QuantumMoments
open Polynomial Finset Set BoundaryMoments RingMoments AdS4CFT3.D4FluxHalfBPSFermiSea
open scoped Polynomial BigOperators Classical
variable {N:ℕ}

def indexedMoment(u:Occupation N)(k:ℕ):ℝ:=moment (Finset.univ.image u.val) k
def shifted(u:Occupation N)(i:Fin N):ℝ:=(u.val i:ℝ)+1

theorem shifted_inj(u:Occupation N):Function.Injective (shifted u):=by
  intro a b E
  apply u.property.injective
  unfold shifted at E
  exact_mod_cast (add_right_cancel E)

theorem moment_polynomial(u:Occupation N)(k:ℕ):
    indexedMoment u k=∑i,(ascPochhammer ℝ k).eval (shifted u i):=by
  rw [indexedMoment,measured_factorial,Finset.sum_image (fun a _ b _ H=>u.property.injective H)]
  apply Finset.sum_congr rfl
  intro i _
  unfold shifted
  rw [show (u.val i:ℝ)+1=((u.val i+1:ℕ):ℝ) by push_cast;rfl,
    ascPochhammer_nat_eq_natCast_ascFactorial]

theorem monic_rising(k:ℕ):IsMonicOfDegree (ascPochhammer ℝ k) k:=
  ⟨ascPochhammer_natDegree ℝ k,monic_ascPochhammer ℝ k⟩

theorem lower_power_to_poly(x y:Fin N→ℝ){k:ℕ}
    (obs:∀j<k,∑i,x i^j=∑i,y i^j){p:ℝ[X]}(K:p.natDegree<k):
    (∑i,p.eval (x i))=∑i,p.eval (y i):=by
  simp_rw [Polynomial.eval_eq_sum_range' K]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ)]
  exact Finset.sum_congr rfl (fun j J=>by rw [←mul_sum,←mul_sum,obs j (mem_range.mp J)])

theorem rising_to_power(x y:Fin N→ℝ)
    (obs:∀k≤N,∑i,(ascPochhammer ℝ k).eval (x i)=∑i,(ascPochhammer ℝ k).eval (y i)):
    ∀k≤N,∑i,x i^k=∑i,y i^k:=by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k IH=>
    intro K
    by_cases K0:k=0
    · subst k;simp
    let p:=ascPochhammer ℝ k-X^k
    have D:p.natDegree<k:=(monic_rising k).natDegree_sub_X_pow K0
    have E:=lower_power_to_poly x y (fun j J=>IH j J (J.le.trans K)) D
    unfold p at E
    simp only [Polynomial.eval_sub,eval_pow,eval_X,Finset.sum_sub_distrib] at E
    linarith only [E,obs k K]

theorem occupation_unique(u v:Occupation N)(obs:∀k≤N,indexedMoment u k=indexedMoment v k):
    u=v:=by
  have pow:=rising_to_power (shifted u) (shifted v) (fun k K=>by
    simpa only [moment_polynomial] using obs k K)
  have image:Finset.univ.image (shifted u)=Finset.univ.image (shifted v):=by
    ext z
    have E:=arbitrary_finite_tests (shifted u) (shifted v) pow (atom z)
    rw [sum_atom _ (shifted_inj u),sum_atom _ (shifted_inj v)] at E
    by_cases A:z∈Finset.univ.image (shifted u) <;>by_cases B:z∈Finset.univ.image (shifted v) <;>simp [A,B] at *
  have ranges:Set.range u.val=Set.range v.val:=by
    ext n
    constructor
    · rintro ⟨i,hi⟩
      have H:(n:ℝ)+1∈Finset.univ.image (shifted u):=mem_image.mpr ⟨i,mem_univ _,by simp [shifted,hi]⟩
      rw [image] at H
      obtain ⟨j,_,H⟩:=mem_image.mp H
      refine ⟨j,?_⟩
      unfold shifted at H
      exact_mod_cast (add_right_cancel H)
    · rintro ⟨i,hi⟩
      have H:(n:ℝ)+1∈Finset.univ.image (shifted v):=mem_image.mpr ⟨i,mem_univ _,by simp [shifted,hi]⟩
      rw [←image] at H
      obtain ⟨j,_,H⟩:=mem_image.mp H
      refine ⟨j,?_⟩
      unfold shifted at H
      exact_mod_cast (add_right_cancel H)
  apply Subtype.ext
  exact (u.property.range_inj_of_wellFoundedLT v.property).mp ranges

theorem finite_young_unique(m n:GNO N)
    (obs:∀k≤N,indexedMoment (fill m) k=indexedMoment (fill n) k):m=n:=by
  have E:=occupation_unique (fill m) (fill n) obs
  exact (unfill_fill m).symm.trans ((congrArg unfill E).trans (unfill_fill n))

#print axioms occupation_unique
#print axioms finite_young_unique
end AdS5CFT4.Moduli.LLM.QuantumMoments
