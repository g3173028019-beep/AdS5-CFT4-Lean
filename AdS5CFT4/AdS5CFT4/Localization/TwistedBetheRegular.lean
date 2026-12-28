import AdS5CFT4.Localization.TwistedBetheHolomorphic
import AdS5CFT4.Localization.DefectIndexThetaResidue
/-! The original q-products are nonvanishing away from the
actual lattice divisors. No nonzero theta hypothesis is
silently imposed on a point already at a pole. -/
noncomputable section
open Complex
namespace AdS5CFT4.Localization.TwistedBethe
open DefectIndexTheta
theorem exp2_int_iff(z:ℂ):exp2 z=1↔∃a:ℤ,z=(a:ℂ):=by
  unfold exp2
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨a,A⟩
    refine ⟨a,?_⟩
    apply mul_left_cancel₀ (show 2*(Real.pi:ℂ)*Complex.I≠0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    rwa [mul_comm ((a:ℂ)) _] at A
  · rintro ⟨a,rfl⟩
    exact ⟨a,by ring⟩
theorem exp2_nat_mul(n:ℕ)(z:ℂ):exp2 ((n:ℂ)*z)=(exp2 z)^n:=by
  induction n with
  |zero=>simp [expZero]
  |succ n IH=>rw [Nat.cast_succ,add_mul,one_mul,exp2_add,IH,pow_succ]
theorem theta_nonzero_lattice {τ:ℂ}(T:0<τ.im)(u:ℂ)
    (R:∀a b:ℤ,u≠(a:ℂ)+(b:ℂ)*τ):physical τ u≠0:=by
  have Q:=qmag T
  unfold physical theta
  apply mul_ne_zero
  · apply poch_nonzero Q;intro n E
    rw [←exp2_nat_mul,←exp2_add] at E
    obtain ⟨a,A⟩:=(exp2_int_iff _).mp E
    apply R a (-(n:ℤ))
    push_cast
    linear_combination A
  · apply poch_nonzero Q;intro n E
    rw [←exp2_sub,←exp2_nat_mul,←exp2_add] at E
    obtain ⟨a,A⟩:=(exp2_int_iff _).mp E
    apply R (-a) ((n:ℤ)+1)
    push_cast
    linear_combination -A
#print axioms theta_nonzero_lattice
end AdS5CFT4.Localization.TwistedBethe
