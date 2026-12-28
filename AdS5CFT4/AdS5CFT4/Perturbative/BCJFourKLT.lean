import AdS5CFT4.Perturbative.BCJFourTrace
/-! # Four-point double copy of two actual Yang–Mills trees
The two actual physical numerators obey the proved kinematic Jacobi.
The standard four-point flat-space gravity KLT amplitude, with
overall i and coupling factors removed, is −s A(1234) Ã(1243).
We derive the equality from the vertex numerators and prove
generalized-gauge independence. The identification of KLT with
the gravitational S-matrix is the external on-shell tree input,
not derived here from the Einstein–Hilbert action. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BCJFour
structure SameMomenta (A B : State) : Prop where
  p : A.p=B.p
  q : A.q=B.q
  r : A.r=B.r
  w : A.w=B.w

theorem same_S {A B : State} (H : SameMomenta A B) : S A=S B := by
  simp only [S,H.p,H.q]
theorem same_T {A B : State} (H : SameMomenta A B) : T A=T B := by
  simp only [T,H.q,H.r]
theorem same_U {A B : State} (H : SameMomenta A B) : U A=U B := by
  simp only [U,H.r,H.p]

def doubleCopy (A B : State) : ℂ :=
  nS A*nS B/S A+nT A*nT B/T A+nU A*nU B/U A

def klt (A B : State) : ℂ := -S A*A1234 A*A1243 B

theorem actual_KLT (A B : State) (H : SameMomenta A B)
    (hs : S A≠0) (ht : T A≠0) (hu : U A≠0) :
    doubleCopy A B=klt A B := by
  unfold doubleCopy klt A1234 A1243
  rw [←same_S H,←same_U H]
  have E:U A= -S A-T A := by linear_combination mandelstam_sum A
  have F:nU A= -nS A-nT A := by linear_combination actual_kinematic_Jacobi A
  have G:nU B= -nS B-nT B := by linear_combination actual_kinematic_Jacobi B
  field_simp [hs,ht,hu]
  rw [E,F,G]
  ring

theorem generalized_gauge_tree {N : ℕ} (A : State) (a b c d : M N) (x : ℂ)
    (hs : S A≠0) (ht : T A≠0) (hu : U A≠0) :
    color a b c d*(nS A+S A*x)/S A+
      color b c a d*(nT A+T A*x)/T A+
      color c a b d*(nU A+U A*x)/U A=amplitude A a b c d := by
  unfold amplitude
  field_simp [hs,ht,hu]
  linear_combination (x*S A*T A*U A)*color_Jacobi a b c d

theorem generalized_gauge_Jacobi (A : State) (x : ℂ) :
    (nS A+S A*x)+(nT A+T A*x)+(nU A+U A*x)=0 := by
  linear_combination actual_kinematic_Jacobi A+x*mandelstam_sum A

theorem generalized_gauge_copy (A B : State) (x : ℂ)
    (hs : S A≠0) (ht : T A≠0) (hu : U A≠0) :
    (nS A+S A*x)*nS B/S A+(nT A+T A*x)*nT B/T A+
      (nU A+U A*x)*nU B/U A=doubleCopy A B := by
  unfold doubleCopy
  field_simp [hs,ht,hu]
  linear_combination (x*S A*T A*U A)*actual_kinematic_Jacobi B

theorem actual_copy_longitudinal (A B : State)
    (hs : S A≠0) (ht : T A≠0) (hu : U A≠0) :
    doubleCopy (longitudinal A) B=0 := by
  rcases actual_Ward_numerators A with ⟨H1,H2,H3⟩
  unfold doubleCopy
  rw [H1,H2,H3]
  change S A*wardCoeff A*nS B/S A+T A*wardCoeff A*nT B/T A+
    U A*wardCoeff A*nU B/U A=0
  field_simp [hs,ht,hu]
  linear_combination (wardCoeff A)*actual_kinematic_Jacobi B

end AdS5CFT4.Perturbative.BCJFour
#print axioms AdS5CFT4.Perturbative.BCJFour.actual_KLT
#print axioms AdS5CFT4.Perturbative.BCJFour.generalized_gauge_copy
#print axioms AdS5CFT4.Perturbative.BCJFour.actual_copy_longitudinal
