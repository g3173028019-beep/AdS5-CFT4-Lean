import AdS5CFT4.SUSY.HarmonicRotationIsometry

/-! Actual SO(2) addition law on full two-site polynomial/exterior
space, derived at the original creation generators and vacuum.
An interior-angle fixed vector is thereby fixed at every real
angle, not just at the angular integration points. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical

lemma weight_add (θ φ:ℝ)(p q:Bool):
    w φ p false*w θ false q+w φ p true*w θ true q=w (θ+φ) p q:=by
  cases p <;>cases q <;>
    simp [w,Real.cos_add,Real.sin_add,←Complex.ofReal_cos,←Complex.ofReal_sin] <;>ring

theorem rotation_add (θ φ:ℝ):T θ*T φ=T (θ+φ):=by
  apply basis.ext
  intro o
  change T θ (T φ (basis o))=T (θ+φ) (basis o)
  rw [←actual_basis_word]
  generalize basisWord o=xs
  induction xs with
  | nil=>simp [wordVal]
  | cons x xs IH=>
    simp only [wordVal,rotate_creator_eval,map_add,map_smul,smul_add,smul_smul]
    rw [IH]
    calc
      _=(w φ x.1 false*w θ false false+w φ x.1 true*w θ true false) •
          createOp (false,x.2) (T (θ+φ) (wordVal xs))+
        (w φ x.1 false*w θ false true+w φ x.1 true*w θ true true) •
          createOp (true,x.2) (T (θ+φ) (wordVal xs)) := by module
      _=_:=by rw [weight_add,weight_add]

theorem rotation_zero:T 0=1:=by
  simpa only [neg_zero,zero_add,rotation_add] using rotation_inverse 0

theorem rotation_multiple (v:PairFock)(θ:ℝ)(H:T θ v=v)(n:ℕ):
    T ((n:ℝ)*θ) v=v:=by
  induction n with
  | zero=>simp [rotation_zero]
  | succ n IH=>
    rw [Nat.cast_succ,add_mul,one_mul,←rotation_add]
    change T ((n:ℝ)*θ) (T θ v)=v
    rw [H,IH]

theorem rotation_reverse (v:PairFock)(θ:ℝ)(H:T θ v=v):T (-θ) v=v:=by
  have R:=congrArg (fun L:PairOp=>L v) (rotation_inverse θ)
  change T (-θ) (T θ v)=v at R
  rwa [H] at R

theorem all_fixed_of_interior (v:PairFock)(H:∀θ∈Set.Ioo 0 (Real.pi/2),T θ v=v):
    ∀θ:ℝ,T θ v=v:=by
  have positive (θ:ℝ)(hθ:0<θ):T θ v=v:=by
    obtain ⟨n,hn⟩:=exists_nat_gt (θ/(Real.pi/2))
    have pn:0<(n:ℝ):=(div_pos hθ (by positivity)).trans hn
    have A:θ/(n:ℝ)∈Set.Ioo 0 (Real.pi/2):=by
      refine ⟨div_pos hθ pn,(div_lt_iff₀ pn).2 ?_⟩
      exact (div_lt_iff₀ (by positivity:0<Real.pi/2)).1 hn |>.trans_eq (mul_comm _ _)
    have M:=rotation_multiple v _ (H _ A) n
    rw [mul_div_cancel₀ _ pn.ne'] at M
    exact M
  intro θ
  rcases lt_trichotomy θ 0 with h|rfl|h
  · simpa using rotation_reverse v (-θ) (positive (-θ) (neg_pos.mpr h))
  · simp [rotation_zero]
  · exact positive θ h

#print axioms rotation_add
#print axioms all_fixed_of_interior
end AdS5CFT4.SUSY.HarmonicPair
