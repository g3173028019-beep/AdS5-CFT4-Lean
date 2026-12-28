import AdS5CFT4.Perturbative.ThermalHardRouting

/-! Absolute convergence of actual rerouted products when the
individual regulated thermal kernels are absolutely integrable
and summable. This is distinct from a formal equality of
totalized infinite sums. Bare DR sum-integrals require the
separately stated subtraction prescription. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalHard
open MeasureTheory

def pairRoute:ℤ×ℤ≃ℤ×ℤ where
  toFun p:=(p.1,p.1-p.2)
  invFun p:=(p.1,p.1-p.2)
  left_inv:=by intro p;ext <;>simp
  right_inv:=by intro p;ext <;>simp

theorem actual_abs_pair(F G:ℤ→Space3→ℂ)(n m:ℤ):
    (∫x:Space3,∫y:Space3,‖F n x*G (n-m) (x-y)‖)=
      (∫x:Space3,‖F n x‖)*(∫y:Space3,‖G (n-m) y‖):=by
  simp only [norm_mul,integral_const_mul]
  have E(x:Space3):(∫y:Space3,‖G (n-m) (x-y)‖)=∫y:Space3,‖G (n-m) y‖:=
    integral_sub_left_eq_self (fun y:Space3=>‖G (n-m) y‖) volume x
  simp_rw [E]
  rw [integral_mul_const]

def normTad(F:ℤ→Space3→ℂ)(n:ℤ):ℝ:=∫x:Space3,‖F n x‖

def normPair(F G:ℤ→Space3→ℂ)(p:ℤ×ℤ):ℝ:=
  ∫x:Space3,∫y:Space3,‖F p.1 x*G (p.1-p.2) (x-y)‖

theorem normTad_nonneg(F:ℤ→Space3→ℂ)(n:ℤ):0≤normTad F n:=
  integral_nonneg (fun _=>norm_nonneg _)

theorem normPair_route(F G:ℤ→Space3→ℂ):
    normPair F G=(fun p:ℤ×ℤ=>normTad F p.1*normTad G p.2) ∘ pairRoute:=by
  funext p
  exact actual_abs_pair F G p.1 p.2

theorem actual_absolute_tower(F G:ℤ→Space3→ℂ)
    (FS:Summable (normTad F))(GS:Summable (normTad G)):
    Summable (normPair F G) ∧
      (∑'p:ℤ×ℤ,normPair F G p)=(∑'n:ℤ,normTad F n)*(∑'n:ℤ,normTad G n):=by
  have E1(n:ℤ):‖normTad F n‖=normTad F n:=Real.norm_of_nonneg (normTad_nonneg F n)
  have E2(n:ℤ):‖normTad G n‖=normTad G n:=Real.norm_of_nonneg (normTad_nonneg G n)
  have A:Summable (fun n:ℤ=>‖normTad F n‖):=by simp_rw [E1];exact FS
  have B:Summable (fun n:ℤ=>‖normTad G n‖):=by simp_rw [E2];exact GS
  let h:ℤ×ℤ→ℝ:=fun p=>normTad F p.1*normTad G p.2
  have S:Summable h:=summable_mul_of_summable_norm A B
  have H:(∑'p:ℤ×ℤ,h p)=(∑'n:ℤ,normTad F n)*(∑'n:ℤ,normTad G n):=
    (tsum_mul_tsum_of_summable_norm A B).symm
  have E:normPair F G=h ∘ pairRoute:=normPair_route F G
  rw [E]
  exact ⟨S.comp_injective pairRoute.injective,(pairRoute.tsum_eq h).trans H⟩

#print axioms actual_absolute_tower
end AdS5CFT4.Perturbative.ThermalHard
