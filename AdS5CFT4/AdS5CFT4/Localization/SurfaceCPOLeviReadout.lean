import AdS5CFT4.Localization.SurfaceCPOQuarticMeasure

/-! Finite-rank colour traces and the normalization used for the surface observable. See arXiv:2406.08541. -/
noncomputable section
open MeasureTheory Finset Complex
namespace AdS5CFT4.Localization.SurfaceCPO
open AdS5CFT4.Protected.Gaussian

variable {I L : Type*} [Fintype I] [LinearOrder I] [Fintype L] [DecidableEq L]

def blockCount (b : I→L) (l : L) : ℂ := ∑i,if b i=l then 1 else 0

def totalColor (I : Type*) [Fintype I] : ℂ := Fintype.card I

theorem count_read (b : I→L) (l : L) :
    blockCount b l = ((univ.filter fun i ↦ b i=l).card:ℂ) := by
  unfold blockCount
  simp [←Finset.sum_filter]

theorem grouped (b : I→L) (f : L→ℂ) :
    (∑i,f (b i))=∑l,blockCount b l*f l := by
  calc
    _=∑i,∑l,if b i=l then f l else 0:=by simp
    _=∑l,∑i,if b i=l then f l else 0:=sum_comm
    _=_:=by
      apply sum_congr rfl;intro l _
      unfold blockCount
      rw [sum_mul]
      apply sum_congr rfl;intro i _
      split_ifs <;>simp

theorem off_count (b : I→L) (i : I) :
    offDegree b i=totalColor I-blockCount b (b i) := by
  unfold offDegree blockCount totalColor
  have K:(∑ _ : I, (1:ℂ))=(Fintype.card I:ℂ):=by simp
  rw [←K]
  classical
  have Q (j:I) : off b i j=1-(if b j=b i then 1 else 0) := by
    by_cases H:b i=b j <;>simp [off,H,eq_comm]
  simp_rw [Q,sum_sub_distrib]

theorem cross_count (b : I→L) (β : L→ℂ) :
    (∑i,∑j,β (b i)*β (b j)*off b i j) =
      (∑l,blockCount b l*β l)^2-∑l,(blockCount b l)^2*(β l)^2 := by
  have R (i:I) : (∑j,β (b j)*off b i j) =
      (∑j,β (b j))-blockCount b (b i)*β (b i) := by
    have K (j:I) : β (b j)*off b i j=β (b j)-
      (if b j=b i then 1 else 0)*β (b i) := by
      by_cases H:b j=b i
      · have K:b i=b j:=H.symm
        rw [off,if_pos K,if_pos H,H,mul_zero,one_mul,sub_self]
      · have K:b i≠b j := fun E ↦H E.symm
        rw [off,if_neg K,if_neg H,mul_one,zero_mul,sub_zero]
    simp_rw [K,sum_sub_distrib,←sum_mul,blockCount]
  calc
    _=∑i,β (b i)*(∑j,β (b j)*off b i j):=by simp_rw [mul_sum,mul_assoc]
    _=∑i,β (b i)*((∑j,β (b j))-blockCount b (b i)*β (b i)):=by simp_rw [R]
    _=(∑i,β (b i))^2-∑i,β (b i)*(blockCount b (b i)*β (b i)):=by
      simp_rw [mul_sub,sum_sub_distrib,←sum_mul,pow_two]
    _=_:=by
      rw [grouped b β,grouped b (fun l ↦β l*(blockCount b l*β l))]
      congr 1
      apply sum_congr rfl;intro l _;ring

theorem levi_quartic (b : I→L) (σ : ℂ) (β : L→ℂ) :
    (∫z,shiftedQuartic b σ (β ∘ b) z ∂ensemble (Edge I)) =
      (∑l,blockCount b l*(β l)^4) +
      σ^2*(2*(∑l,blockCount b l*β l)^2+
        2*∑l,blockCount b l*(2*totalColor I-3*blockCount b l)*(β l)^2) +
      2*σ^4*(∑l,blockCount b l*(totalColor I-blockCount b l)^2) := by
  rw [shifted_exact]
  simp only [Function.comp_apply]
  rw [cross_count]
  simp_rw [off_count]
  rw [grouped b (fun l ↦(β l)^4),
    grouped b (fun l ↦(β l)^2*(totalColor I-blockCount b l)),
    grouped b (fun l ↦(totalColor I-blockCount b l)^2)]
  have E : 4*(∑l,blockCount b l*((β l)^2*(totalColor I-blockCount b l))) -
      2*(∑l,blockCount b l^2*β l^2)=
        2*∑l,blockCount b l*(2*totalColor I-3*blockCount b l)*β l^2 := by
    rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro l _;ring
  linear_combination σ^2*E

def physicalScale (g : ℝ) : ℂ := Complex.I * (g/(4*Real.pi))

theorem scale_square (g : ℝ) :
    physicalScale g^2 = -(g^2:ℂ)/(16*(Real.pi:ℂ)^2) := by
  unfold physicalScale
  rw [mul_pow,Complex.I_sq,div_pow]
  ring

theorem scale_four (g : ℝ) :
    physicalScale g^4 = (g^4:ℂ)/(256*(Real.pi:ℂ)^4) := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,scale_square,neg_div,neg_pow_two,div_pow]
  ring

theorem physical_quartic (b : I→L) (g : ℝ) (β : L→ℂ) :
    (∫z,shiftedQuartic b (physicalScale g) (β ∘ b) z ∂ensemble (Edge I)) =
      (∑l,blockCount b l*(β l)^4) -
      (g^2:ℂ)/(16*(Real.pi:ℂ)^2)*(2*(∑l,blockCount b l*β l)^2+
        2*∑l,blockCount b l*(2*totalColor I-3*blockCount b l)*(β l)^2) +
      (g^4:ℂ)/(128*(Real.pi:ℂ)^4)*(∑l,blockCount b l*(totalColor I-blockCount b l)^2) := by
  rw [levi_quartic,scale_square,scale_four]
  ring

#print axioms cross_count
#print axioms physical_quartic
end AdS5CFT4.Localization.SurfaceCPO
