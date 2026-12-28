import AdS5CFT4.Localization.MassBarnes
/-! # Coupling derivatives of the true Barnes curvature
Only a compact-amplitude bound is used to differentiate its first series;
the second-derivative bound holds uniformly on the whole real line. -/
open Real Set Filter
noncomputable section
namespace AdS5CFT4.Localization.MassCurvature
open MassKernel

def b1 (j : ℕ) (x : ℝ) := 4*p j*x*(3*(p j)^2-x^2)/((p j)^2+x^2)^3
def b2 (j : ℕ) (x : ℝ) := 12*p j*((p j)^4-6*(p j)^2*x^2+x^4)/((p j)^2+x^2)^4
def K1 (x : ℝ) := ∑' j,b1 j x
def K2 (x : ℝ) := ∑' j,b2 j x

theorem dk (j : ℕ) (x : ℝ) : HasDerivAt (curvature j) (b1 j x) x := by
  have n := p_pos j
  have h := hasDerivAt_id' x
  have d := (h.pow 2).const_add ((p j)^2)
  apply ((((h.pow 2).const_mul 2).fun_mul ((h.pow 2).const_add (3*(p j)^2))).fun_div
    ((d.pow 2).const_mul (p j)) (by change p j*((p j)^2+x^2)^2≠0;positivity)).congr_deriv
  unfold b1;dsimp;field_simp;ring
theorem dk1 (j : ℕ) (x : ℝ) : HasDerivAt (b1 j) (b2 j x) x := by
  have n := p_pos j
  have h := hasDerivAt_id' x
  have d := (h.pow 2).const_add ((p j)^2)
  apply (((h.const_mul (4*p j)).fun_mul ((h.pow 2).const_sub (3*(p j)^2))).fun_div
    (d.pow 3) (by change ((p j)^2+x^2)^3≠0;positivity)).congr_deriv
  unfold b2;dsimp;field_simp;ring

theorem bound1 (j : ℕ) (x : ℝ) : |b1 j x| ≤ 12*|x|/(p j)^3 := by
  let n := p j
  let D := n^2+x^2
  have N : 0<n := p_pos j
  have G : 0<D := by dsimp [D];positivity
  have O : n^2≤D := by unfold D;linarith [sq_nonneg x]
  have S : |3*n^2-x^2|≤3*D := by apply abs_le.mpr;unfold D;constructor <;> nlinarith [sq_nonneg n,sq_nonneg x]
  change |4*n*x*(3*n^2-x^2)/D^3| ≤ 12*|x|/n^3
  rw [abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0<4*n),abs_of_pos (pow_pos G 3)]
  calc _ ≤ 4*n*|x| *(3*D)/D^3 := by gcongr
       _ = 12*n*|x|/D^2 := by field_simp <;> ring
       _ ≤ 12*n*|x|/(n^2)^2 := by gcongr
       _ = _ := by field_simp <;> ring

theorem bound2 (j : ℕ) (x : ℝ) : |b2 j x| ≤ 36/(p j)^3 := by
  let n := p j
  let D := n^2+x^2
  have N : 0<n := p_pos j
  have G : 0<D := by dsimp [D];positivity
  have O : n^2≤D := by unfold D;linarith [sq_nonneg x]
  have S : |n^4-6*n^2*x^2+x^4|≤3*D^2 := by
    apply abs_le.mpr;unfold D;constructor <;> nlinarith only [show 0≤n^4 by positivity,show 0≤x^4 by positivity,show 0≤n^2*x^2 by positivity]
  change |12*n*(n^4-6*n^2*x^2+x^4)/D^4| ≤ 36/n^3
  rw [abs_div,abs_mul,abs_of_pos (by positivity : 0<12*n),abs_of_pos (pow_pos G 4)]
  calc _ ≤ 12*n*(3*D^2)/D^4 := by gcongr
       _ = 36*n/D^2 := by field_simp <;> ring
       _ ≤ 36*n/(n^2)^2 := by gcongr
       _ = _ := by field_simp <;> ring

theorem dK (x : ℝ) : HasDerivAt kernel (K1 x) x := by
  let R := |x|+1
  have rp : 0<R := by unfold R;positivity
  apply hasDerivAt_tsum_of_isPreconnected (t:=Ioo (-R) R) (y₀:=0)
    ((sum_moment (by decide : 1<3)).mul_left (12*R)) isOpen_Ioo isPreconnected_Ioo (fun j y _ ↦dk j y)
  · intro j y hy;rw [norm_eq_abs];refine (bound1 j y).trans ?_
    rw [←div_eq_mul_one_div];exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hy.1.le,hy.2.le⟩) (by norm_num)) (pow_nonneg (p_pos j).le 3)
  · constructor <;> linarith
  · simp [curvature]
  · exact ⟨by unfold R;linarith [neg_abs_le x],by unfold R;linarith [le_abs_self x]⟩

theorem dK1 (x : ℝ) : HasDerivAt K1 (K2 x) x := by
  apply hasDerivAt_tsum_of_isPreconnected (t:=Set.univ) (y₀:=0)
    ((sum_moment (by decide : 1<3)).mul_left 36) isOpen_univ isPreconnected_univ (fun j y _ ↦dk1 j y)
  · intro j y _;simpa only [norm_eq_abs,←div_eq_mul_one_div] using bound2 j y
  · trivial
  · simp [b1]
  · trivial

theorem global (x : ℝ) : |K1 x| ≤ 12*|x| *moment 3 ∧ |K2 x| ≤ 36*moment 3 := by
  have h1 := (sum_moment (by decide : 1<3)).mul_left (12*|x|)
  have h2 := (sum_moment (by decide : 1<3)).mul_left 36
  constructor
  · have b (j : ℕ) : ‖b1 j x‖ ≤ (12*|x|)*(1/p j^3) := (bound1 j x).trans_eq (by ring)
    have S := Summable.of_nonneg_of_le (fun j ↦norm_nonneg (b1 j x)) b h1
    have H := (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum b h1)
    simpa only [K1,norm_eq_abs,tsum_mul_left,moment] using H
  · have b (j : ℕ) : ‖b2 j x‖ ≤ 36*(1/p j^3) := (bound2 j x).trans_eq (by ring)
    have S := Summable.of_nonneg_of_le (fun j ↦norm_nonneg (b2 j x)) b h2
    have H := (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum b h2)
    simpa only [K2,norm_eq_abs,tsum_mul_left,moment] using H
#print axioms dK1
#print axioms global
end AdS5CFT4.Localization.MassCurvature
