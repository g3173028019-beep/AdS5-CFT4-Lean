import AdS5CFT4.Perturbative.DoubleLogLadderVolume
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! Closed all-order diagonal of the literal two-bound constrained
log ladder. The Catalan appearing after the Mellin integral is a
derived count, not a supplied coefficient of the answer. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleLog
open Real Set
open scoped Interval

theorem vol_one {A B:ℝ} (HA:0≤A) (HB:A≤B) :
    vol 1 A B=w 0 A B:=by
  have F (z:ℝ):(∫ x in (0:ℝ)..min A z,vol 0 x z)=min A z:=by simp [vol]
  rw [vol]
  simp_rw [F]
  have C:Continuous (fun z:ℝ=>min A z):=continuous_const.min continuous_id
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (C.intervalIntegrable 0 A) (C.intervalIntegrable A B)]
  have E:(∫ z in (0:ℝ)..A,min A z)=∫ z in (0:ℝ)..A,z:=by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le HA] at hz
    exact min_eq_right hz.2
  have G:(∫ z in A..B,min A z)=∫ z in A..B,A:=by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le HB] at hz
    exact min_eq_left hz.1
  rw [E,G,intervalIntegral.integral_const]
  have H: (∫ z in (0:ℝ)..A,z)=A^2/2:=by
    simpa using (integral_pow (n:=1) (a:=0) (b:=A))
  rw [H]
  norm_num [w]
  ring

theorem all_volume (n:ℕ) (A B:ℝ) (HA:0≤A) (HB:A≤B) :
    vol (n+1) A B=w n A B:=by
  induction n generalizing A B with
  | zero=>exact vol_one HA HB
  | succ n ih=>exact vol_step ih HA HB

theorem diagonal_volume (n:ℕ) (L:ℝ) (H:0≤L) :
    vol n L L=L^(2*n)/((n.factorial:ℝ)*((n+1).factorial:ℝ)):=by
  cases n with
  | zero=>simp [vol]
  | succ n=>
    rw [all_volume n L L H le_rfl]
    unfold w
    rw [←pow_add,←pow_add,show 2*(n+1)=(n+1)+(n+1) by omega,
      show n+2+n=(n+1)+(n+1) by omega]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp <;>ring

/-- All-order ladder contribution with actual ordered-volume coefficient. -/
def term (a L:ℝ) (n:ℕ):ℝ:=a^n*vol n L L

theorem term_exact (a L:ℝ) (n:ℕ) (H:0≤L) :
    term a L n=(a*L^2)^n/((n.factorial:ℝ)*((n+1).factorial:ℝ)):=by
  rw [term,diagonal_volume n L H,pow_mul,mul_pow]
  ring

theorem term_nonneg {a L:ℝ} (ha:0≤a) (hL:0≤L) (n:ℕ):0≤term a L n:=by
  rw [term_exact a L n hL]
  positivity

theorem all_terms_summable {a L:ℝ} (ha:0≤a) (hL:0≤L) :
    Summable (term a L):=by
  have S:=Real.summable_pow_div_factorial (a*L^2)
  apply Summable.of_nonneg_of_le (term_nonneg ha hL) _ S
  intro n
  rw [term_exact a L n hL,←div_div]
  exact div_le_self (by positivity) (by exact_mod_cast (Nat.factorial_pos (n+1)))

/-- Bessel I₁(x) normalized at x=0; x²=4aL² as in Eq.3.4.
The actual series is reconstructed from the ordered volumes. -/
def normalizedI1 (x:ℝ):ℝ:=∑' n:ℕ,((x/2)^2)^n/((n.factorial:ℝ)*((n+1).factorial:ℝ))
def amplitude (a L:ℝ):ℝ:=∑'n:ℕ,term a L n

theorem true_ladder_Bessel {a L:ℝ} (ha:0≤a) (hL:0≤L) :
    amplitude a L=normalizedI1 (2*sqrt a*L):=by
  unfold amplitude normalizedI1
  apply tsum_congr
  intro n
  rw [term_exact a L n hL,show 2*sqrt a*L/2=sqrt a*L by ring,show (sqrt a*L)^2=a*L^2 by rw [mul_pow,Real.sq_sqrt ha] ]

#print axioms diagonal_volume
#print axioms true_ladder_Bessel
end AdS5CFT4.Perturbative.DoubleLog
