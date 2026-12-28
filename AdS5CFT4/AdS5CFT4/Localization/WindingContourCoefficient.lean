import AdS5CFT4.Localization.WindingContourFourier
/-! # Exact finite Laguerre coefficient on a genuine Fourier contour
No asymptotic replacement of the positive original matrix-model polynomial.
The absolutely-integrable Fourier series selects the literal finite diagonal. -/
noncomputable section
open Finset Real Complex MeasureTheory
open scoped BigOperators
namespace AdS5CFT4.Localization.HighWinding
private theorem diagonal_sum (c r : ℝ) (n : ℕ) :
    (∑' p : ℕ×ℕ, if p.1+p.2=n then (2*π:ℂ)*(genMajor c r p:ℂ) else 0)=
      (2*π:ℂ)*(r:ℂ)^n*(associatedAtNeg (n+1) c:ℂ) := by
  classical
  rw [tsum_eq_sum (s:=range (n+1) ×ˢ range (n+1))]
  · rw [sum_product]
    have row (m : ℕ) (hm : m∈range (n+1)) :
        (∑ j ∈ range (n+1), if m+j=n then (2*π:ℂ)*(genMajor c r (m,j):ℂ) else 0)=
          (2*π:ℂ)*(r:ℂ)^n*(((n+1).choose (m+1):ℂ)*(c:ℂ)^m/m.factorial) := by
      have M := mem_range.mp hm
      rw [sum_eq_single (n-m)]
      · rw [if_pos (by omega : m+(n-m)=n)]
        unfold genMajor
        simp only [Prod.fst,Prod.snd]
        rw [show n-m+m+1=n+1 by omega,show m+(n-m)=n by omega]
        push_cast;ring
      · intro j _ hj
        rw [if_neg (by omega : m+j≠n)]
      · intro J
        exact (J (mem_range.mpr (by omega))).elim
    rw [associatedAtNeg,Complex.ofReal_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [row m hm]
    push_cast;ring
  · intro p hp
    rw [if_neg]
    intro H
    exact hp (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
theorem exact_coefficient {c r : ℝ} (hc : 0≤c) (hr : 0≤r) (hr' : r<1) (n : ℕ) :
    (∫t, (1-circleZ r t)⁻¹^2 * Complex.exp ((c:ℂ)*circleZ r t/(1-circleZ r t)) * wave (-(n:ℤ)) t ∂cut)
      = (2*π:ℂ)*(r:ℂ)^n*(associatedAtNeg (n+1) c:ℂ) := by
  rw [integrated_series hc hr hr',diagonal_sum]
#print axioms exact_coefficient
end AdS5CFT4.Localization.HighWinding
