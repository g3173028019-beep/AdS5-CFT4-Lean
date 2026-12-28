import AdS5CFT4.Perturbative.BESAllBessel
import AdS5CFT4.Perturbative.BESAllCharges
import Mathlib.Analysis.Normed.Ring.InfiniteSum
/-! # Actual all-charge BES phase on the real-momentum physical sheet.
The physical infinite series is an independently specified input, not
a claimed uniquely solved crossing bootstrap. Every actual coefficient
is now a finite integral and every actual real-momentum charge has
strict geometric decay; hence absolute convergence of the full
triangular double sum. The scalar is a real phase with exact exchange
unitarity. Mirror-sheet continuation/crossing identity and finite-volume
quantization remain separate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex MagnonRep
set_option backward.isDefEq.respectTransparency false
def chargeRadius (g p q:ℝ):ℝ:=max |amplitude g p| |amplitude g q|
theorem chargeRadius_nonneg (g p q:ℝ):0≤chargeRadius g p q:=(abs_nonneg _).trans (le_max_left _ _)
theorem chargeRadius_lt_one (g p q:ℝ):chargeRadius g p q<1:=max_lt (amplitude_abs_lt_one _ _) (amplitude_abs_lt_one _ _)
def chargeWedge (g p q:ℝ) (n m:ℕ):ℝ:=chargeReal g p n*chargeReal g q m-chargeReal g q n*chargeReal g p m
theorem chargeWedge_bound (g p q:ℝ) (n m:ℕ):
    |chargeWedge g p q n m|≤8*(chargeRadius g p q)^(n+1)*(chargeRadius g p q)^(m+1)/(((n:ℝ)+1)*((m:ℝ)+1)):=by
  let r:=chargeRadius g p q
  have R:0≤r:=chargeRadius_nonneg _ _ _
  have P:|amplitude g p|≤r:=le_max_left _ _
  have Q:|amplitude g q|≤r:=le_max_right _ _
  have A:=all_charge_decay g p n r P
  have B:=all_charge_decay g q m r Q
  have C:=all_charge_decay g q n r Q
  have D:=all_charge_decay g p m r P
  unfold chargeWedge
  calc
    _≤|chargeReal g p n*chargeReal g q m|+|chargeReal g q n*chargeReal g p m|:=by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (chargeReal g p n*chargeReal g q m) (-(chargeReal g q n*chargeReal g p m))
    _≤(2*r^(n+1)/((n:ℝ)+1))*(2*r^(m+1)/((m:ℝ)+1))+(2*r^(n+1)/((n:ℝ)+1))*(2*r^(m+1)/((m:ℝ)+1)):=by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul A B (abs_nonneg _) (by positivity)) (mul_le_mul C D (abs_nonneg _) (by positivity))
    _=_:=by change _=8*r^(n+1)*r^(m+1)/(((n:ℝ)+1)*((m:ℝ)+1));field_simp;ring
def allTerm (g p q:ℝ) (k:ℕ×ℕ):ℝ:=if k.1<k.2 then allCoefficient g k.1 k.2*chargeWedge g p q k.1 k.2 else 0
theorem allTerm_bound (g p q:ℝ) (k:ℕ×ℕ):
    |allTerm g p q k|≤64*g^2*zeta 2*(chargeRadius g p q)^(k.1+1)*(chargeRadius g p q)^(k.2+1):=by
  have R:=chargeRadius_nonneg g p q
  have Z:0≤zeta 2:=(zetaPos (by decide)).le
  rcases k with ⟨n,m⟩
  unfold allTerm
  dsimp only
  split
  · rw [abs_mul]
    calc
      _≤(8*g^2*((n:ℝ)+1)*((m:ℝ)+1)*zeta 2)*
       (8*(chargeRadius g p q)^(n+1)*(chargeRadius g p q)^(m+1)/(((n:ℝ)+1)*((m:ℝ)+1))):=by
        exact mul_le_mul (allCoefficient_bound _ _ _) (chargeWedge_bound _ _ _ _ _) (abs_nonneg _) (by positivity)
      _=_:=by field_simp <;>ring
  · rw [abs_zero];positivity
theorem allPhase_abs_summable (g p q:ℝ):Summable (fun k:ℕ×ℕ=>|allTerm g p q k|):=by
  let r:=chargeRadius g p q
  have P:0≤r:=chargeRadius_nonneg _ _ _
  have Q:r<1:=chargeRadius_lt_one _ _ _
  have S:Summable (fun n:ℕ=>r^(n+1)):=by
    simpa only [pow_succ] using (summable_geometric_of_lt_one P Q).mul_right r
  have A:=S.mul_of_nonneg S (fun _=>by positivity) (fun _=>by positivity)
  have B:=A.mul_left (64*g^2*zeta 2)
  have C:Summable (fun k:ℕ×ℕ=>64*g^2*zeta 2*(r^(k.1+1)*r^(k.2+1))):=B
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ C
  intro k
  calc
    _≤64*g^2*zeta 2*r^(k.1+1)*r^(k.2+1):=allTerm_bound _ _ _ _
    _=_:=by ring
theorem allPhase_summable (g p q:ℝ):Summable (allTerm g p q):=by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using allPhase_abs_summable g p q
def theta (g p q:ℝ):ℝ:=∑'k:ℕ×ℕ,allTerm g p q k
theorem term23_actual (g p q:ℝ):allTerm g p q (0,1)=theta23 g p q:=by
  unfold allTerm chargeWedge theta23
  norm_num [allCoefficient23,charge_real0,charge_real1] <;>ring
theorem term_exchange (g p q:ℝ) (k:ℕ×ℕ):allTerm g q p k= -allTerm g p q k:=by
  unfold allTerm chargeWedge
  split <;>ring
theorem theta_exchange (g p q:ℝ):theta g q p= -theta g p q:=by
  unfold theta
  rw [←tsum_neg]
  exact tsum_congr (term_exchange g p q)
theorem theta_diagonal (g p:ℝ):theta g p p=0:=by linarith [theta_exchange g p p]
def scalarPhase (g p q:ℝ):ℂ:=phase (theta g p q)
theorem scalarPhase_unitary (g p q:ℝ):‖scalarPhase g p q‖=1:=by unfold scalarPhase phase;rw [Complex.norm_exp_ofReal_mul_I]
theorem scalarPhase_exchange (g p q:ℝ):scalarPhase g p q*scalarPhase g q p=1:=by
  unfold scalarPhase
  rw [←phase_add,theta_exchange g p q,add_neg_cancel]
  simp [phase]
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.allPhase_abs_summable
#print axioms AdS5CFT4.Perturbative.BES.scalarPhase_exchange
