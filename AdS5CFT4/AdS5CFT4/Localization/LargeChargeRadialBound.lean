import AdS5CFT4.Localization.LargeChargeRadialLimit
/-! Uniform finite-walk moment bound in all radial excitation and
probe degree. For a degree-p test choose a smaller scale r with
r(a+i+p+1) ≤ 1, so every reachable entry is nonnegative and has
column sum  ≤ 4. This gives an honest domination for exponential
readouts after returning to the desired heavy-charge scale. -/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.LargeChargeRadial
open TTStarRadialMeasure TTStarLaguerreTower TTStarHankel MassLocal
lemma basis_raise_zero(a r:ℝ):
    op r*basis a r 0=basis a r 1+C (stay a r 0)*basis a r 0:=by
  unfold op basis stay
  simp [P]
  ring
lemma entry_step_zero{N:ℕ}(N2:1<N)(r:ℝ)(p j:ℕ):
    entry N2 r (p+1) 0 j=entry N2 r p 1 j+
      stay (shape N) r 0*entry N2 r p 0 j:=by
  unfold entry
  rw [pow_succ,mul_assoc (op r^p),basis_raise_zero]
  simp only [mul_add,add_mul,map_add,add_div]
  rw [show op r^p*(C (stay (shape N) r 0)*basis (shape N) r 0)*basis (shape N) r j=
      C (stay (shape N) r 0)*(op r^p*basis (shape N) r 0*basis (shape N) r j) by ring,
      radial_read_C,mul_div_assoc]
lemma stay_bound{a r:ℝ}(A:0<a)(R:0<r)(i p:ℕ)(H:r*(a+i+p+2) ≤ 1):
    0 ≤ stay a r i ∧ stay a r i ≤ 2:=by
  unfold stay
  constructor
  · positivity
  · have E:a+2*(i:ℝ) ≤ 2*(a+i+p+2):=by linarith [show (0:ℝ) ≤ (p:ℝ) by positivity]
    calc r*(a+2*(i:ℝ)) ≤ r*(2*(a+i+p+2)):=mul_le_mul_of_nonneg_left E R.le
      _ ≤ 2:=by nlinarith only [H]
lemma down_bound{a r:ℝ}(A:0<a)(R:0<r)(i p:ℕ)(HI : 0 < i)(H:r*(a+i+p+2) ≤ 1):
    0 ≤ down a r i ∧ down a r i ≤ 1:=by
  have J:(1:ℝ) ≤ i:=by exact_mod_cast HI
  have K:0 ≤ a+i-1:=by linarith
  have B:r*(i:ℝ) ≤ 1:=(mul_le_mul_of_nonneg_left (by linarith [show (0:ℝ) ≤ (p:ℝ) by positivity]) R.le).trans H
  have C:r*(a+i-1) ≤ 1:=(mul_le_mul_of_nonneg_left (by linarith [show (0:ℝ) ≤ (p:ℝ) by positivity]) R.le).trans H
  unfold down
  rw [show r^2*(i:ℝ)*(a+i-1)=(r*i)*(r*(a+i-1)) by ring]
  exact ⟨mul_nonneg (by positivity) (by positivity),by simpa using mul_le_mul B C (by positivity) (by norm_num)⟩
theorem entry_bounds{N:ℕ}(N2:1<N){r:ℝ}(R:0<r)(p i j:ℕ)
    (H:r*(shape N+i+p+1) ≤ 1):
    0 ≤ entry N2 r p i j ∧ entry N2 r p i j ≤ (4:ℝ)^p:=by
  induction p generalizing i j with
  | zero=>
    rw [entry_zero N2 R,pow_zero]
    split_ifs <;> norm_num
  | succ p ih=>
    have H':r*(shape N+i+p+2) ≤ 1:=by push_cast at H;convert H using 1;ring
    have A:=shape_positive N2
    obtain ⟨S0,S1⟩:=stay_bound A R i p H'
    have HU:r*(shape N+(i+1:ℕ)+p+1) ≤ 1:=by push_cast;convert H' using 1;ring
    have HM:r*(shape N+i+p+1) ≤ 1:=(mul_le_mul_of_nonneg_left (by linarith) R.le).trans H'
    obtain ⟨U0,U1⟩:=ih (i+1) j HU
    obtain ⟨M0,M1⟩:=ih i j HM
    cases i with
    | zero=>
      rw [entry_step_zero]
      constructor
      · positivity
      · have E:=mul_le_mul S1 M1 M0 (by norm_num:0 ≤ (2:ℝ))
        rw [pow_succ]
        linarith [show 0 ≤ (4:ℝ)^p by positivity]
    | succ i=>
      rw [entry_step]
      have HL:r*(shape N+i+p+1) ≤ 1:=(mul_le_mul_of_nonneg_left (by push_cast;linarith) R.le).trans H'
      obtain ⟨L0,L1⟩:=ih i j HL
      obtain ⟨D0,D1⟩:=down_bound A R (i+1) p (by omega) H'
      constructor
      · positivity
      · have E:=mul_le_mul S1 M1 M0 (by norm_num:0 ≤ (2:ℝ))
        have F:=mul_le_mul D1 L1 L0 (by norm_num:0 ≤ (1:ℝ))
        rw [pow_succ]
        linarith
#print axioms entry_bounds
end AdS5CFT4.Localization.LargeChargeRadial
