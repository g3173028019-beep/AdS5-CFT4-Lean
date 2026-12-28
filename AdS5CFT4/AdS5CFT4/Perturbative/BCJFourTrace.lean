import AdS5CFT4.Perturbative.BCJFourWard
/-! # True four-point single-trace ordering and tree BCJ relation.
Trace decomposition is an actual finite-rank color equality. No
linear independence of trace words is required at small N. The three
ordered partials are the coefficients from the explicit expansion.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BCJFour
def trace4 {N : ℕ} (a b c d : M N) : ℂ := (a*(b*(c*d))).trace

theorem cycle4 {N : ℕ} (a b c d : M N) :
    trace4 a b c d=trace4 b c d a := by
  unfold trace4
  rw [Matrix.trace_mul_comm a, Matrix.mul_assoc, Matrix.mul_assoc]

theorem color_trace {N : ℕ} (a b c d : M N) :
    color a b c d=trace4 a b c d-trace4 a b d c-trace4 a c d b+trace4 a d c b := by
  unfold color comm
  simp only [mul_sub,sub_mul,Matrix.trace_sub,Matrix.mul_assoc]
  change trace4 a b c d-trace4 b a c d-(trace4 a b d c-trace4 b a d c)=_
  rw [cycle4 b a c d,cycle4 b a d c]
  ring

def A1234 (A : State) : ℂ := nS A/S A-nT A/T A
def A1243 (A : State) : ℂ := nU A/U A-nS A/S A
def A1324 (A : State) : ℂ := nT A/T A-nU A/U A

theorem actual_trace_ordering {N : ℕ} (A : State) (a b c d : M N) :
    amplitude A a b c d=
      (trace4 a b c d+trace4 a d c b)*A1234 A+
      (trace4 a b d c+trace4 a c d b)*A1243 A+
      (trace4 a c b d+trace4 a d b c)*A1324 A := by
  unfold amplitude A1234 A1243 A1324
  rw [color_trace a b c d,color_trace b c a d,color_trace c a b d]
  rw [cycle4 b c a d,cycle4 c a d b,
    cycle4 b c d a,cycle4 c d a b,cycle4 d a b c,
    cycle4 b a d c,cycle4 b d a c,cycle4 d a c b]
  rw [cycle4 c a b d,cycle4 c b d a,cycle4 b d a c,cycle4 d a c b,
    cycle4 c d b a,cycle4 d b a c,cycle4 b a c d]
  ring
theorem photon_decoupling (A : State) : A1234 A+A1243 A+A1324 A=0 := by
  unfold A1234 A1243 A1324;ring
theorem actual_BCJ_relation (A : State) (hs : S A≠0) (ht : T A≠0) (hu : U A≠0) :
    S A*A1234 A=U A*A1324 A := by
  unfold A1234 A1324
  have E:U A= -S A-T A := by linear_combination mandelstam_sum A
  have F:nU A= -nS A-nT A := by linear_combination actual_kinematic_Jacobi A
  field_simp [hs,ht,hu]
  rw [E,F]
  ring

end AdS5CFT4.Perturbative.BCJFour
#print axioms AdS5CFT4.Perturbative.BCJFour.actual_trace_ordering
#print axioms AdS5CFT4.Perturbative.BCJFour.actual_BCJ_relation
