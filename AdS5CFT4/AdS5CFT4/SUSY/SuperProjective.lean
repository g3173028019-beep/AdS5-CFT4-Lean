import AdS5CFT4.SUSY.SuperBlocks
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Removing the real central line, rather than silently calling su = psu
An even representative is a pair satisfying the actual (2,2)- and compact
anti-Hermitian conditions and the common-trace condition. The traceless normal
form removes a simultaneous imaginary scalar identity; two representatives
give the same class exactly when they differ by this line. Odd polarizations
are not quotiented. All three types of brackets have explicit projective outputs.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Super
open scoped Matrix

@[ext] structure RawEven where
  a : TMat
  d : FMat
  real' : EvenReal a d

def traceMean (X : RawEven) : ℂ := X.d.trace/4
def normal (X : RawEven) : TMat × FMat :=
  (X.a - traceMean X • 1, X.d - traceMean X • 1)

theorem traceMean_imaginary (X : RawEven) : star (traceMean X) = -traceMean X := by
  have h : X.dᴴ = -X.d := eq_neg_of_add_eq_zero_left X.real'.2.1
  have e := congrArg Matrix.trace h
  rw [Matrix.trace_conjTranspose, Matrix.trace_neg] at e
  simp [traceMean, star_div₀, e]; ring

theorem pureImaginary_iff (c : ℂ) : star c = -c ↔ ∃ r : ℝ, c = r*Complex.I := by
  constructor
  · intro h
    have re := congrArg Complex.re h
    simp [Complex.star_def] at re
    refine ⟨c.im, Complex.ext ?_ ?_⟩ <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith
  · rintro ⟨r,rfl⟩; simp [Complex.star_def, mul_comm]

private theorem trT (c : ℂ) : (c • (1 : TMat)).trace = 4*c := by
  simp [Matrix.trace_smul, Matrix.trace_one, T4,S2, smul_eq_mul]; ring
private theorem trF (c : ℂ) : (c • (1 : FMat)).trace = 4*c := by
  simp [Matrix.trace_smul, Matrix.trace_one, F4, smul_eq_mul]; ring

theorem normal_traceless (X : RawEven) : (normal X).1.trace=0 ∧ (normal X).2.trace=0 := by
  simp [normal,Matrix.trace_sub,trT,trF,traceMean,X.real'.2.2]

theorem normal_real (X : RawEven) : EvenReal (normal X).1 (normal X).2 := by
  have ha := eq_neg_of_add_eq_zero_left X.real'.1
  have hd := eq_neg_of_add_eq_zero_left X.real'.2.1
  constructor
  · change (X.a - traceMean X • 1)ᴴ*H + H*(X.a-traceMean X • 1) = 0
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,traceMean_imaginary,ha,neg_smul]
    abel
  constructor
  · change (X.d-traceMean X • 1)ᴴ + (X.d-traceMean X • 1) = 0
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      traceMean_imaginary,hd,neg_smul]
    abel
  · rw [(normal_traceless X).1,(normal_traceless X).2]

def centralShift (X Y : RawEven) : Prop :=
  ∃ c : ℂ, star c = -c ∧ X.a=Y.a+c • 1 ∧ X.d=Y.d+c • 1

theorem normal_eq_iff_central (X Y : RawEven) : normal X = normal Y ↔ centralShift X Y := by
  constructor
  · intro h
    refine ⟨traceMean X-traceMean Y, by simp [traceMean_imaginary]; abel, ?_, ?_⟩
    · have e := congrArg Prod.fst h
      change X.a-traceMean X • 1 = Y.a-traceMean Y • 1 at e
      calc _ = (X.a-traceMean X • 1) + traceMean X • 1 := (sub_add_cancel _ _).symm
           _ = _ := by rw [e,sub_smul]; abel
    · have e := congrArg Prod.snd h
      change X.d-traceMean X • 1 = Y.d-traceMean Y • 1 at e
      calc _ = (X.d-traceMean X • 1) + traceMean X • 1 := (sub_add_cancel _ _).symm
           _ = _ := by rw [e,sub_smul]; abel
  · rintro ⟨c,_,ha,hd⟩
    have hm : traceMean X = traceMean Y+c := by
      simp [traceMean,hd,Matrix.trace_add,trF]; ring
    apply Prod.ext <;> simp [normal,ha,hd,hm,add_smul] <;> abel

def centralSetoid : Setoid RawEven := Setoid.ker normal
def EvenClass := Quotient centralSetoid
def proj (X : RawEven) : EvenClass := Quotient.mk _ X

theorem projective_classes_equal (X Y : RawEven) : proj X = proj Y ↔ centralShift X Y :=
  Quotient.eq.trans (normal_eq_iff_central X Y)

def normalOfClass (x : EvenClass) : RawEven := Quotient.liftOn x
  (fun X ↦ ⟨(normal X).1,(normal X).2,normal_real X⟩) (by
    rintro X Y h; change normal X = normal Y at h
    apply RawEven.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h)

theorem normalOfClass_traceless (x : EvenClass) :
    (normalOfClass x).a.trace=0 ∧ (normalOfClass x).d.trace=0 := by
  induction x using Quotient.inductionOn with | _ X => exact normal_traceless X

def evenAction (x : EvenClass) (B : SpinFlavor) : SpinFlavor :=
  (normalOfClass x).a*B - B*(normalOfClass x).d

theorem unchanged_odd_action (X : RawEven) (B : SpinFlavor) :
    evenAction (proj X) B=X.a*B-B*X.d := by
  change (X.a-traceMean X • 1)*B - B*(X.d-traceMean X • 1) = _
  simp [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul] <;> abel

def oddPair (B C : SpinFlavor) : EvenClass :=
  proj ⟨oddTop B C,oddBottom B C,odd_odd_real B C⟩

def evenPair (x y : EvenClass) : EvenClass :=
  let X := normalOfClass x; let Y := normalOfClass y
  proj ⟨X.a*Y.a-Y.a*X.a,X.d*Y.d-Y.d*X.d,even_even_real X.real' Y.real'⟩

theorem odd_real_dimension : Module.finrank ℝ SpinFlavor=32 := by
  calc
    Module.finrank ℝ SpinFlavor = Fintype.card T4 * Fintype.card F4 * Module.finrank ℝ ℂ := Module.finrank_matrix ℝ ℂ T4 F4
    _ = 32 := by norm_num [T4,S2,F4]

#print axioms projective_classes_equal
#print axioms unchanged_odd_action
#print axioms odd_real_dimension
end AdS5CFT4.SUSY.Super
