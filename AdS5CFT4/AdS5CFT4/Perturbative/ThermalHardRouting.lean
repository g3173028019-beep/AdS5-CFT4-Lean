import AdS5CFT4.Perturbative.ThermalHardThreeVertex

/-! Real Matsubara-lattice and spatial loop-momentum routing.
The underlying bare vacuum sum-integrals are UV divergent,
so these true shift/Fubini identities apply to integrable
regulated factors. In the graph readout the conventional
dimensional-regularization shift invariance and vanishing
of scaleless vacuum tadpoles are explicit scheme inputs;
we do not evaluate divergent bare integrals by Lean's
totalized value. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalHard
open Real Filter MeasureTheory
open scoped Topology

abbrev Space3:=Fin 3→ℝ
def matFrequency(T:ℝ)(fermion:Bool)(n:ℤ):ℝ:=
  2*π*T*((n:ℝ)+(if fermion then 1/2 else 0))

theorem frequency_diff_same(T:ℝ)(f:Bool)(n m:ℤ):
    matFrequency T f n-matFrequency T f m=matFrequency T false (n-m):=by
  cases f <;>simp [matFrequency,Int.cast_sub] <;>ring

theorem frequency_diff_FB(T:ℝ)(n m:ℤ):
    matFrequency T true n-matFrequency T false m=matFrequency T true (n-m):=by
  simp [matFrequency,Int.cast_sub];ring

def modeReflect(n:ℤ):ℤ≃ℤ where
  toFun m:=n-m
  invFun m:=n-m
  left_inv m:=by change n-(n-m)=m;omega
  right_inv m:=by change n-(n-m)=m;omega

def thermalIntegral(F:ℤ→Space3→ℂ):ℂ:=∑'n:ℤ,∫x:Space3,F n x

theorem actual_inner_shift(G:ℤ→Space3→ℂ)(n:ℤ)(x:Space3):
    (∑'m:ℤ,∫y:Space3,G (n-m) (x-y))=thermalIntegral G:=by
  have E(m:ℤ):(∫y:Space3,G (n-m) (x-y))=∫y:Space3,G (n-m) y:=
    integral_sub_left_eq_self (G (n-m)) volume x
  simp_rw [E]
  exact (modeReflect n).tsum_eq (fun m=>∫y:Space3,G m y)

def regularizedDouble(F G:ℤ→Space3→ℂ):ℂ:=
  ∑'n:ℤ,∫x:Space3,F n x*(∑'m:ℤ,∫y:Space3,G (n-m) (x-y))

theorem true_routed_factorization(F G:ℤ→Space3→ℂ)
    (FI:∀n,Integrable (F n))(GI:∀n,Integrable (G n))
    (FS:Summable (fun n:ℤ=>∫x:Space3,‖F n x‖))
    (GS:Summable (fun n:ℤ=>∫x:Space3,‖G n x‖)):
    regularizedDouble F G=thermalIntegral F*thermalIntegral G:=by
  unfold regularizedDouble
  simp_rw [actual_inner_shift,integral_mul_const,tsum_mul_right]
  rfl

def scalarProp {D:ℕ}(P:Vec D):ℂ:=(sqV P)⁻¹

theorem cubic_cancel {D:ℕ}(P Q R:Vec D)(H:∀i,P i+Q i+R i=0)
    (A:sqV P≠0)(B:sqV Q≠0)(C:sqV R≠0):
    tripleDot (cubicVertex P Q R) (cubicVertex P Q R)*
      scalarProp P*scalarProp Q*scalarProp R=
      3*((D:ℂ)-1)*(scalarProp P*scalarProp Q+
        scalarProp Q*scalarProp R+scalarProp R*scalarProp P):=by
  rw [conserved_cubic P Q R H]
  unfold scalarProp
  field_simp [A,B,C] <;>ring

theorem diff_dot {D:ℕ}(P Q:Vec D):
    2*dotV P Q=sqV P+sqV Q-sqV (P-Q):=by
  have E(i:Fin D):2*(P i*Q i)=P i*P i+Q i*Q i-((P-Q) i)*((P-Q) i):=by
    simp only [Pi.sub_apply];ring
  have S:=congrArg (fun X:Vec D=>∑i,X i) (funext E)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at S
  exact S

theorem crossed_numerator_cancel {D:ℕ}(P Q:Vec D)
    (A:sqV P≠0)(B:sqV Q≠0)(C:sqV (P-Q)≠0):
    dotV P Q*scalarProp P*scalarProp Q*scalarProp (P-Q)=
      (scalarProp Q*scalarProp (P-Q)+scalarProp P*scalarProp (P-Q)-scalarProp P*scalarProp Q)/2:=by
  have E:=diff_dot P Q
  unfold scalarProp
  field_simp [A,B,C]
  linear_combination E

/-- Three cubic contractions join two ordered 3-leg vertices.
The perturbative expansion has 2!, each symmetrized vertex 3!,
and exactly 3! bijections through their three propagators. -/
theorem cubic_symmetry: ((Fintype.card (Equiv.Perm (Fin 3))):ℚ)/(2*((Nat.factorial 3:ℕ):ℚ)^2)=1/12:=by
  norm_num [Fintype.card_perm]

#print axioms true_routed_factorization
#print axioms cubic_cancel
#print axioms crossed_numerator_cancel
end AdS5CFT4.Perturbative.ThermalHard
