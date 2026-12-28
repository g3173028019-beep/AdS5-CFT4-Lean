import AdS5CFT4.Localization.BetaClockVacua
/-! # Actual irreducibility of primitive rational clock branch
At unit m mod n, an actual arbitrary complex colour matrix commuting
with both the clock and the cyclic shift must be scalar. This is a
full finite-dimensional commutant calculation, not an assertion of
irreducibility by naming the representation. At nonzero scalar
amplitudes the selected rational vacuum therefore has only the
central continuous commutant; the tracefree endomorphism commutant
vanishes in characteristic zero.
-/
open Matrix ZMod AddChar Finset
noncomputable section
namespace AdS5CFT4.Localization.BetaClockCentralizer
open BetaMonomial BetaClockVacua
variable {n:ℕ} [NeZero n]

theorem right_mon(A:Colour n)(a:ZMod n)(f:ZMod n→ℂ)(i j:ZMod n):
    (A*mon a f) i j=A i (j+a)*f j:=by
  rw [Matrix.mul_apply]
  simp only [mon,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]

theorem left_mon(A:Colour n)(a:ZMod n)(f:ZMod n→ℂ)(i j:ZMod n):
    (mon a f*A) i j=f (i-a)*A (i-a) j:=by
  rw [Matrix.mul_apply]
  have E(k:ZMod n):i=k+a↔k=i-a:=by constructor <;>intro H <;>rw [H] <;>ring
  simp only [mon,E,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]

theorem clock_distinct {m:ZMod n}(M:IsUnit m){i j:ZMod n}(H:i≠j):
    χ (m*i)≠χ (m*j):=by
  intro E
  have J:=injective_stdAddChar E
  obtain ⟨u,U⟩:=M
  rw [←U] at J
  have F:=congrArg (fun z:ZMod n ↦↑u⁻¹*z) J
  exact H (by simpa [←mul_assoc] using F)

theorem offdiag_zero {m:ZMod n}(M:IsUnit m){A:Colour n}(F:A*clock m=clock m*A)
    {i j:ZMod n}(H:i≠j):A i j=0:=by
  have E:=congrFun (congrFun F i) j
  rw [clock,right_mon,left_mon,add_zero,sub_zero] at E
  have J:(χ (m*j)-χ (m*i))*A i j=0:=by linear_combination E
  exact (mul_eq_zero.mp J).resolve_left (sub_ne_zero.mpr (clock_distinct M (Ne.symm H)))

theorem shift_step {A:Colour n}(F:A*S=S*A)(j:ZMod n):
    A (j+1) (j+1)=A j j:=by
  have E:=congrFun (congrFun F (j+1)) j
  rw [S,right_mon,left_mon,add_sub_cancel_right,mul_one,one_mul] at E
  exact E

theorem all_diagonal {A:Colour n}(F:A*S=S*A)(j:ZMod n):A j j=A 0 0:=by
  have H:∀k:ℕ,A (k:ZMod n) (k:ZMod n)=A 0 0:=by
    intro k
    induction k with
    | zero => simp
    | succ k I =>
      rw [Nat.cast_succ,shift_step F,I]
  simpa using H j.val

theorem scalar_commutant {m:ZMod n}(M:IsUnit m)(A:Colour n):
    (A*clock m=clock m*A ∧ A*S=S*A)↔∃z:ℂ,A=z •(1:Colour n):=by
  constructor
  · rintro ⟨F,G⟩
    refine ⟨A 0 0,?_⟩
    ext i j
    by_cases E:i=j
    · subst j
      simp [Matrix.smul_apply,Matrix.one_apply,all_diagonal G]
    · simp [Matrix.smul_apply,Matrix.one_apply,E,offdiag_zero M F E]
  · rintro ⟨z,rfl⟩
    simp [Matrix.smul_mul,Matrix.mul_smul]

theorem tracefree_commutant {m:ZMod n}(M:IsUnit m)(A:Colour n)(H:trace A=0)
    (F:A*clock m=clock m*A)(G:A*S=S*A):A=0:=by
  obtain ⟨z,E⟩:=(scalar_commutant M A).1 ⟨F,G⟩
  rw [E,Matrix.trace_smul,Matrix.trace_one,ZMod.card,smul_eq_mul] at H
  have N:(n:ℂ)≠0:=by exact_mod_cast (NeZero.ne n)
  have Z:z=0:=(mul_eq_zero.mp H).resolve_right N
  simp [E,Z]

#print axioms scalar_commutant
#print axioms tracefree_commutant
end AdS5CFT4.Localization.BetaClockCentralizer
