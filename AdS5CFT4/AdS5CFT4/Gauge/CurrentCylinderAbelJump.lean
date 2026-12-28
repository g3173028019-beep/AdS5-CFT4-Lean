import AdS5CFT4.Gauge.CurrentCylinderAbel
/-! True real-time Wightman discontinuity on a finite Fourier
test space. Its signed limiting spectral weights are the same
actual global Maxwell charge residues; absence of other
Fourier labels is checked, not a contact-term fit. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder.Abel
open Real Complex Set Filter MeasureTheory Finset
open scoped Topology Interval BigOperators
lemma char_cont(k:ℤ):Continuous (char k):=by unfold char;fun_prop
lemma kernel_cont {e:ℝ}(ep:0<e)(A:ℝ)(l:ℕ)(sign:ℤ):Continuous (kernel A e l sign):=by
  have Z:Continuous (z sign e):=continuous_const.mul (char_cont sign)
  apply (continuous_const.mul (Z.pow _)).div (continuous_const.sub (Z.pow _))
  intro t
  have h:‖z sign e t‖<1:=by
    unfold z
    rw [norm_mul,char_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  intro H
  have P:z sign e t^2=1:=by
    simp only [Pi.sub_apply,Pi.pow_apply] at H
    linear_combination -H
  have N:=congrArg norm P
  rw [norm_pow,norm_one] at N
  nlinarith [norm_nonneg (z sign e t)]

theorem same_label {e:ℝ}(ep:0<e)(A:ℝ)(l j:ℕ)(sign:ℤ)(hs:sign≠0):
    moment A e l sign (sign*(E l j:ℤ))=(A*Real.exp (-e)^E l j:ℝ):=by
  rw [literal_Abel_moment ep,tsum_eq_single j]
  · simp
  · intro n hn
    have Z:sign*(E l n:ℤ)≠sign*(E l j:ℤ):=by
      intro H
      have Q:=mul_left_cancel₀ hs H
      unfold E at Q
      push_cast at Q
      omega
    simp [Z]

theorem opposite_label {e:ℝ}(ep:0<e)(A:ℝ)(l j:ℕ)(sign:ℤ)(hs:sign≠0):
    moment A e l sign (-sign*(E l j:ℤ))=0:=by
  rw [literal_Abel_moment ep]
  have H(n:ℕ):sign*(E l n:ℤ)≠ -sign*(E l j:ℤ):=by
    intro H
    have B:sign*(E l n:ℤ)=sign*(-(E l j:ℤ)):=by rw [H];ring
    have Q:=mul_left_cancel₀ hs B
    unfold E at Q
    push_cast at Q
    omega
  simp only [H,ite_false,tsum_zero]
def jump(A e:ℝ)(l:ℕ)(t:ℝ):ℂ:=kernel A e l (-1) t-kernel A e l 1 t
def smeared(A e:ℝ)(l:ℕ)(k:ℤ):ℂ:=∫t in (0:ℝ)..1,jump A e l t*char (-k) t
lemma jump_cont {e:ℝ}(ep:0<e)(A:ℝ)(l:ℕ):Continuous (jump A e l):=
  (kernel_cont ep A l (-1)).sub (kernel_cont ep A l 1)
lemma smeared_moment {e:ℝ}(ep:0<e)(A:ℝ)(l:ℕ)(k:ℤ):
    smeared A e l k=moment A e l (-1) k-moment A e l 1 k:=by
  unfold smeared jump moment
  simp only [sub_mul]
  have F:IntervalIntegrable (fun t=>kernel A e l (-1) t*char (-k) t) volume 0 1:=
    (((kernel_cont ep A l (-1)).mul (char_cont (-k))).intervalIntegrable ..)
  have G:IntervalIntegrable (fun t=>kernel A e l 1 t*char (-k) t) volume 0 1:=
    (((kernel_cont ep A l 1).mul (char_cont (-k))).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub F G]

theorem physical_jump_tests {e:ℝ}(ep:0<e)(A:ℝ)(l n:ℕ):
    smeared A e l (-(E l n:ℤ))=((A*Real.exp (-e)^E l n:ℝ):ℂ) ∧
    smeared A e l (E l n:ℤ)= -((A*Real.exp (-e)^E l n:ℝ):ℂ):=by
  have a:=same_label ep A l n (-1) (by norm_num)
  have b:=same_label ep A l n 1 (by norm_num)
  have c:=opposite_label ep A l n (-1) (by norm_num)
  have d:=opposite_label ep A l n 1 (by norm_num)
  simp only [neg_mul,one_mul,neg_neg] at a b c d
  constructor <;> rw [smeared_moment ep]
  · rw [a,d,sub_zero]
  · rw [c,b,zero_sub]

theorem actual_no_other_label {e:ℝ}(ep:0<e)(A:ℝ)(l:ℕ)(k:ℤ)
    (h:∀n:ℕ,k≠(E l n:ℤ) ∧ k≠-(E l n:ℤ)):
    smeared A e l k=0:=by
  rw [smeared_moment ep,literal_Abel_moment ep,literal_Abel_moment ep]
  have H(n:ℕ):-(E l n:ℤ)≠k:=(h n).2.symm
  have G(n:ℕ):(E l n:ℤ)≠k:=(h n).1.symm
  simp [H,G]

theorem true_discontinuity_limit(A:ℝ)(l n:ℕ):
    Tendsto (fun e=>smeared A e l (-(E l n:ℤ))) (𝓝[>] (0:ℝ)) (𝓝 (A:ℂ)) ∧
    Tendsto (fun e=>smeared A e l (E l n:ℤ)) (𝓝[>] (0:ℝ)) (𝓝 (-(A:ℂ))):=by
  have C:ContinuousAt (fun e:ℝ=>((A*Real.exp (-e)^E l n:ℝ):ℂ)) 0:=by fun_prop
  have H:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [neg_zero,Real.exp_zero,one_pow,mul_one] at H
  refine ⟨H.congr' ?_,H.neg.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (physical_jump_tests (show 0<e from he) A l n).1.symm
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (physical_jump_tests (show 0<e from he) A l n).2.symm

theorem actual_bulk_discontinuity {L g2:ℝ}(lp:0<L)(gp:0<g2)(l n:ℕ)(hl:1≤l):
    Tendsto (fun e=>smeared (L/g2*AdS5CFT4.Gauge.GlobalMaxwell.angularEigen true l) e l (-(E l n:ℤ))) (𝓝[>] (0:ℝ))
      (𝓝 ((AdS5CFT4.Gauge.GlobalMaxwell.ChargeResidue.poleWeight L g2 l n:ℝ):ℂ)):=by
  rw [AdS5CFT4.Gauge.GlobalMaxwell.ChargeResidue.true_charge_weight lp gp l n hl]
  exact (true_discontinuity_limit _ l n).1

#print axioms physical_jump_tests
#print axioms actual_no_other_label
#print axioms true_discontinuity_limit
#print axioms actual_bulk_discontinuity
end AdS5CFT4.Gauge.CurrentCylinder.Abel
