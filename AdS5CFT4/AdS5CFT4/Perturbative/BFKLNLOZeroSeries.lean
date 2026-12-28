import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-! # Actual NLO BFKL n=0 series
Kotikov–Lipatov hep-ph/0208220v3 equations (21)–(23):
at n=0 all digamma differences disappear and
Φ(0,γ)=2∑ β′(k+1)/(k+γ).
Retain the actual alternating β′ series, show absolute convergence,
and pair it into a positive series with explicit tail control.
The corrected published NLO eigenkernel is an external physical input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.NLO
open Real Filter Finset
open scoped Topology

def zTerm (s n : ℕ) : ℝ := 1/((n:ℝ)+1)^s
def zeta (s : ℕ) : ℝ := ∑'n,zTerm s n
theorem zsum {s : ℕ} (H : 1<s) : Summable (zTerm s) := by
  have A:=Real.summable_one_div_nat_pow.mpr H
  have B:=A.comp_injective (i:=fun n:ℕ=>n+1) (fun a b e=>by dsimp at e;omega)
  unfold zTerm
  simpa [Function.comp_def] using B

def a (k r : ℕ) : ℝ := 1/((k:ℝ)+r+1)^2
def alt (k r : ℕ) : ℝ := (-1:ℝ)^r*a k r
def β (k : ℕ) : ℝ := -∑'r,alt k r
def b (k : ℕ) : ℝ := ∑'r,alt k r

theorem a_pos (k r : ℕ) : 0<a k r := by unfold a;positivity
theorem a_decreasing (k r : ℕ) : a k (r+1)<a k r := by
  unfold a;push_cast
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) r]
theorem a_summable (k : ℕ) : Summable (a k) := by
  have A:Summable (fun r:ℕ=>zTerm 2 (k+r)) :=
    (zsum (by norm_num : 1<2)).comp_injective (i:=fun r:ℕ=>k+r) (fun a b h=>by dsimp at h;omega)
  unfold a
  simpa [zTerm,Nat.cast_add] using A

theorem alt_abs (k r : ℕ) : |alt k r|=a k r := by
  simp [alt,abs_mul,abs_pow,abs_of_pos (a_pos k r)]
theorem alt_summable (k : ℕ) : Summable (alt k) := by
  have A:Summable (fun r=>|alt k r|):=by simp_rw [alt_abs];exact a_summable k
  exact A.of_norm

def pair (k r : ℕ) : ℝ := a k (2*r)-a k (2*r+1)
theorem pair_pos (k r : ℕ) : 0<pair k r := sub_pos.mpr (a_decreasing k (2*r))

theorem pair_summable (k : ℕ) : Summable (pair k) :=
  ((a_summable k).comp_injective (i:=fun r:ℕ=>2*r) (fun a b h=>by dsimp at h;omega)).sub
    ((a_summable k).comp_injective (i:=fun r:ℕ=>2*r+1) (fun a b h=>by dsimp at h;omega))

theorem β_pair (k : ℕ) : b k=∑'r,pair k r := by
  have E (r:ℕ):alt k (2*r)=a k (2*r):=by unfold alt;rw [pow_mul];norm_num
  have O (r:ℕ):alt k (2*r+1)= -a k (2*r+1):=by unfold alt;rw [pow_succ,pow_mul];norm_num
  have E' := (alt_summable k).comp_injective (i:=fun r:ℕ=>2*r) (fun a b h=>by dsimp at h;omega)
  have O' := (alt_summable k).comp_injective (i:=fun r:ℕ=>2*r+1) (fun a b h=>by dsimp at h;omega)
  have Z:=tsum_even_add_odd E' O'
  unfold b
  rw [←Z]
  simp_rw [E,O,tsum_neg]
  unfold pair
  rw [←sub_eq_add_neg]
  exact (((a_summable k).comp_injective (i:=fun r:ℕ=>2*r) (fun a b h=>by dsimp at h;omega)).hasSum.sub
    ((a_summable k).comp_injective (i:=fun r:ℕ=>2*r+1) (fun a b h=>by dsimp at h;omega)).hasSum).tsum_eq.symm

theorem b_pos (k : ℕ) : 0<b k := by
  rw [β_pair]
  exact (pair_pos k 0).trans_le ((pair_summable k).le_tsum 0 (fun r _=>(pair_pos k r).le))

theorem b_shift (k : ℕ) : b k+b (k+1)=a k 0 := by
  unfold b
  rw [(alt_summable k).tsum_eq_zero_add]
  have E (r:ℕ):alt k (r+1)= -alt (k+1) r := by
    unfold alt a
    push_cast
    rw [pow_succ,show (k:ℝ)+((r:ℝ)+1)+1=(k:ℝ)+1+(r:ℝ)+1 by ring]
    ring
  simp_rw [E,tsum_neg]
  simp [alt]

theorem b_le (k : ℕ) : b k≤a k 0 := by
  have H:=b_shift k
  linarith [b_pos (k+1)]

def pTerm (k : ℕ) : ℝ := b k/((k:ℝ)+1/2)
def phi0 : ℝ := 2*∑'k,β k/((k:ℝ)+1/2)
def P : ℝ := ∑'k,pTerm k

theorem p_nonneg (k : ℕ) : 0≤pTerm k := div_nonneg (b_pos k).le (by positivity)
theorem p_upper (k : ℕ) : pTerm k≤2*zTerm 3 k := by
  unfold pTerm
  apply (div_le_div_of_nonneg_right (b_le k) (by positivity)).trans
  unfold a zTerm
  simp only [Nat.cast_zero,add_zero]
  have H:0<(k:ℝ)+1/2:=by positivity
  have J:0<(k:ℝ)+1:=by positivity
  field_simp [H.ne',J.ne']
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

theorem p_summable : Summable pTerm :=
  Summable.of_nonneg_of_le p_nonneg p_upper ((zsum (by norm_num : 1<3)).mul_left 2)

theorem phi0_actual : phi0= -2*P := by
  unfold phi0 β P pTerm b
  simp_rw [neg_div,tsum_neg]
  ring

theorem P_bounds : 0<P ∧ P≤2*zeta 3 := by
  refine ⟨?_,?_⟩
  · exact (div_pos (b_pos 0) (by norm_num)).trans_le (p_summable.le_tsum 0 (fun r _=>p_nonneg r))
  · unfold P zeta
    rw [←tsum_mul_left]
    exact p_summable.tsum_le_tsum p_upper ((zsum (by norm_num : 1<3)).mul_left 2)

end AdS5CFT4.Perturbative.Regge.NLO
#print axioms AdS5CFT4.Perturbative.Regge.NLO.β_pair
#print axioms AdS5CFT4.Perturbative.Regge.NLO.P_bounds
