import AdS5CFT4.Perturbative.BFKLNLOIntercept
import AdS5CFT4.Perturbative.BFKLNLOTail
/-! # Exact vanishing at odd conformal spin n=1, ν=0, through NLO.
Use the same literal corrected Kotikov–Lipatov Eq.(22) with M=1,
1−Mtilde=1, deriving required adjacent Euler-series relations.
The two-reggeon odd singlet result is unconditional within the
physical kernel input. Its extension to the BLV three-reggeon
Odderon uses the generalized bootstrap (arXiv:1307.3985 §4.2), not
proved here. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.NLO
open Real Filter Finset
open scoped Topology

def tri (k : ℕ) : ℝ := ∑'r,a k r
theorem tri_step (k : ℕ) : tri (k+1)-tri k= -a k 0 := by
  unfold tri
  rw [(a_summable k).tsum_eq_zero_add]
  have E : (∑'r,a k (r+1))=∑'r,a (k+1) r := by
    apply tsum_congr;intro r;unfold a;push_cast;ring
  rw [E];ring

def digTerm (k r : ℕ) : ℝ := invLevel 1 r-invLevel (k+1) r
def dig (k : ℕ) : ℝ := ∑'r,digTerm k r

theorem digTerm_nonneg (k r : ℕ) : 0≤digTerm k r := by
  unfold digTerm invLevel
  push_cast
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem digTerm_upper (k r : ℕ) : digTerm k r≤(k:ℝ)*zTerm 2 r := by
  unfold digTerm invLevel zTerm;push_cast
  have H:0<(r:ℝ)+1:=by positivity
  have J:0<(k:ℝ)+(r:ℝ)+1:=by positivity
  field_simp [H.ne',J.ne']
  nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) (show 0≤1+(r:ℝ) by positivity)]

theorem dig_summable (k : ℕ) : Summable (digTerm k) :=
  Summable.of_nonneg_of_le (digTerm_nonneg k) (digTerm_upper k) ((zsum (by norm_num : 1<2)).mul_left (k:ℝ))

theorem dig_step (k : ℕ) : dig (k+1)-dig k=1/((k:ℝ)+1) := by
  have A:=(dig_summable (k+1)).hasSum.sub (dig_summable k).hasSum
  have B:=telescoping (level_lim (k+1)) (level_decrease (by omega : 0<k+1))
  have E (r:ℕ):digTerm (k+1) r-digTerm k r=invLevel (k+1) r-invLevel (k+1) (r+1) := by
    unfold digTerm invLevel
    push_cast
    rw [show (k:ℝ)+1+1+r=(k:ℝ)+1+(r+1) by ring]
    ring
  unfold dig
  rw [←A.tsum_eq]
  simp_rw [E]
  rw [B.tsum_eq]
  simp [invLevel]

theorem beta_step (k : ℕ) : β (k+1)+β k= -a k 0 := by
  have E:=b_shift k
  change -(b (k+1))+-b k=_
  linarith

def altCube (k : ℕ) : ℝ := (-1:ℝ)^k*zTerm 3 k

theorem altCube_sum : HasSum altCube ((3/4)*zeta 3) := by
  have A:Summable altCube := by
    apply Summable.of_norm
    have Z:=zsum (by norm_num : 1<3)
    have E (k:ℕ):‖altCube k‖=zTerm 3 k := by
      simp [altCube,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg
        (show 0≤zTerm 3 k by unfold zTerm;positivity)]
    simp_rw [E];exact Z
  have E:=A.comp_injective (i:=fun k:ℕ=>2*k) (fun a b h=>by dsimp at h;omega)
  have O:=A.comp_injective (i:=fun k:ℕ=>2*k+1) (fun a b h=>by dsimp at h;omega)
  have X (k:ℕ):altCube (2*k)=zTerm 3 (2*k) := by unfold altCube;rw [pow_mul];norm_num
  have Y (k:ℕ):altCube (2*k+1)= -(1/8)*zTerm 3 k := by
    unfold altCube
    rw [pow_succ,pow_mul,even_term];norm_num <;>ring
  have T:=tsum_even_add_odd E O
  simp_rw [X,Y,tsum_mul_left] at T
  have Z:=zsum (by norm_num : 1<3)
  have ZE:=Z.comp_injective (i:=fun k:ℕ=>2*k) (fun a b h=>by dsimp at h;omega)
  have ZO:=Z.comp_injective (i:=fun k:ℕ=>2*k+1) (fun a b h=>by dsimp at h;omega)
  have S:=tsum_even_add_odd ZE ZO
  simp_rw [even_term,tsum_mul_left] at S
  have V:(∑'k,altCube k)=(3/4)*zeta 3 := by unfold zeta;linarith
  rw [←V]
  exact A.hasSum

def phiOddTerm (k : ℕ) : ℝ :=
  (-1:ℝ)^(k+1)/((k:ℝ)+1)*
    (tri (k+1)-tri k+(-1:ℝ)^(k+1)*(β (k+1)+β k)-
      (dig (k+1)-dig k)/((k:ℝ)+1))

theorem phiOdd_term (k : ℕ) : phiOddTerm k=2*altCube k-zTerm 3 k := by
  rw [phiOddTerm,tri_step,beta_step,dig_step]
  unfold a altCube zTerm
  simp only [Nat.cast_zero,add_zero,pow_succ]
  have P:0<(k:ℝ)+1:=by positivity
  have E:((-1:ℝ)^k)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  field_simp [P.ne']
  linear_combination -E

def phiOdd : ℝ := ∑'k,phiOddTerm k

theorem odd_phi_value : HasSum phiOddTerm (zeta 3/2) := by
  have H:=(altCube_sum.mul_left 2).sub (zsum (by norm_num : 1<3)).hasSum
  have E:2*((3/4)*zeta 3)-zeta 3=zeta 3/2 := by ring
  change HasSum (fun k=>2*altCube k-zTerm 3 k) (2*((3/4)*zeta 3)-zeta 3) at H
  rw [E] at H
  exact H.congr_fun phiOdd_term

def chiOdd : ℝ := 2*dig 0-dig 0-dig 0
def psiSecondOdd : ℝ := -2*zeta 3
def deltaOdd : ℝ := 2*psiSecondOdd+6*zeta 3-2*zeta 2*chiOdd-4*phiOdd

theorem actual_odd_zero : chiOdd=0 ∧ deltaOdd=0 := by
  have E:chiOdd=0 := by unfold chiOdd;ring
  refine ⟨E,?_⟩
  unfold deltaOdd psiSecondOdd phiOdd
  rw [E,odd_phi_value.tsum_eq];ring
def jOdd (g:ℝ) := 1+4*g*(chiOdd+g*deltaOdd)
theorem odd_intercept_one (g : ℝ) : jOdd g=1 := by
  unfold jOdd
  rw [actual_odd_zero.1,actual_odd_zero.2];ring

end AdS5CFT4.Perturbative.Regge.NLO
#print axioms AdS5CFT4.Perturbative.Regge.NLO.actual_odd_zero
#print axioms AdS5CFT4.Perturbative.Regge.NLO.odd_intercept_one
