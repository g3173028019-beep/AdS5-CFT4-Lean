import AdS5CFT4.Moduli.STUAngleKK
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! The field-theory Cartan charges of arbitrary finite-colour ordered
trace words in the three complex scalars and their conjugates. These
are the true rotations of the six real matrix fields, not separately
assigned abstract integer labels. Charge counting survives any
finite-N trace relations. No interacting operator completeness claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU.Cartan
open Complex Matrix
abbrev Col(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def complexScalar {N:ℕ}(X Y:Fin 3→Col N)(a:Fin 3):Col N:=X a+Complex.I•Y a
def rotX {N:ℕ}(θ:Charge)(X Y:Fin 3→Col N)(a:Fin 3):Col N:=
  (Real.cos (θ a):ℂ)•X a-(Real.sin (θ a):ℂ)•Y a
def rotY {N:ℕ}(θ:Charge)(X Y:Fin 3→Col N)(a:Fin 3):Col N:=
  (Real.sin (θ a):ℂ)•X a+(Real.cos (θ a):ℂ)•Y a
def phase(t:ℝ):ℂ:=Complex.exp (t*Complex.I)
theorem actual_Z_rotation {N:ℕ}(θ:Charge)(X Y:Fin 3→Col N)(a:Fin 3):
    complexScalar (rotX θ X Y) (rotY θ X Y) a=phase (θ a)•complexScalar X Y a:=by
  ext i j
  simp [complexScalar,rotX,rotY,phase,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Matrix.smul_apply,smul_eq_mul]
  linear_combination -(Real.sin (θ a):ℂ)*Y a i j*Complex.I_mul_I
theorem phase_add(t u:ℝ):phase (t+u)=phase t*phase u:=by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
theorem phase_zero:phase 0=1:=by simp [phase]
theorem phase_conj(t:ℝ):star (phase t)=phase (-t):=by
  unfold phase
  rw [Complex.star_def,←Complex.exp_conj]
  simp
def Letter:=Fin 3×Bool
def eval {N:ℕ}(Z:Fin 3→Col N)(l:Letter):Col N:=if l.2 then (Z l.1)ᴴ else Z l.1
def sign(l:Letter):ℤ:=if l.2 then -1 else 1
def wgt(l:Letter)(i:Fin 3):ℤ:=if l.1=i then sign l else 0
def countWord : List Letter→Fin 3→ℤ
  | [],_=>0
  | l::ls,i=>wgt l i+countWord ls i
def wAngle(θ:Charge)(l:Letter):ℝ:=(sign l:ℝ)*θ l.1
def angleSum(θ:Charge)(w:List Letter):ℝ:=(countWord w 0:ℝ)*θ 0+(countWord w 1:ℝ)*θ 1+(countWord w 2:ℝ)*θ 2
theorem letter_actual {N:ℕ}(θ:Charge)(X Y:Fin 3→Col N)(l:Letter):
    eval (complexScalar (rotX θ X Y) (rotY θ X Y)) l=
      phase (wAngle θ l)•eval (complexScalar X Y) l:=by
  unfold eval wAngle sign
  by_cases h:l.2=true
  · simp only [h,ite_true,Int.cast_neg,Int.cast_one,neg_one_mul]
    rw [actual_Z_rotation,Matrix.conjTranspose_smul,phase_conj]
  · have hf:l.2=false:=Bool.eq_false_of_not_eq_true h
    simp only [hf,Bool.false_eq_true,ite_false,Int.cast_one,one_mul]
    rw [actual_Z_rotation]
theorem letter_angle(θ:Charge)(l:Letter):
    (wgt l 0:ℝ)*θ 0+(wgt l 1:ℝ)*θ 1+(wgt l 2:ℝ)*θ 2=wAngle θ l:=by
  rcases l with ⟨a,b⟩
  have h:∀a:Fin 3,a=0∨a=1∨a=2:=by decide
  rcases h a with h0|h1|h2 <;>subst a <;>norm_num [wgt,wAngle]
theorem angle_cons(θ:Charge)(l:Letter)(w:List Letter):
    angleSum θ (l::w)=wAngle θ l+angleSum θ w:=by
  unfold angleSum
  simp only [countWord,Int.cast_add]
  rw [←letter_angle θ l]
  ring
def word {N:ℕ}(F:Letter→Col N):List Letter→Col N
  | []=>1
  | l::ls=>F l*word F ls
def traceWord {N:ℕ}(Z:Fin 3→Col N)(w:List Letter):ℂ:=Matrix.trace (word (eval Z) w)
theorem true_word_phase {N:ℕ}(θ:Charge)(X Y:Fin 3→Col N)(w:List Letter):
    word (eval (complexScalar (rotX θ X Y) (rotY θ X Y))) w=
      phase (angleSum θ w)•word (eval (complexScalar X Y)) w:=by
  induction w with
  | nil=>simp [word,angleSum,countWord,phase_zero]
  | cons l ls ih=>
    simp only [word,letter_actual,ih,angle_cons,phase_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_comm (phase (angleSum θ ls)) (phase (wAngle θ l))]
theorem true_trace_charge {N:ℕ}(θ:Charge)(X Y:Fin 3→Col N)(w:List Letter):
    traceWord (complexScalar (rotX θ X Y) (rotY θ X Y)) w=
      phase (angleSum θ w)*traceWord (complexScalar X Y) w:=by
  unfold traceWord
  rw [true_word_phase,Matrix.trace_smul,smul_eq_mul]
theorem actual_word_conjugation {N:ℕ}(U V:Col N)(uv:U*V=1)(vu:V*U=1)(F:Letter→Col N)(w:List Letter):
    word (fun l=>U*F l*V) w=U*word F w*V:=by
  induction w with
  | nil=>simp [word,uv]
  | cons l ls ih=>
    simp only [word,ih]
    calc
      _=U*F l*(V*U)*word F ls*V:=by noncomm_ring
      _=_:=by rw [vu,mul_one];noncomm_ring
theorem true_colour_invariance {N:ℕ}(U V:Col N)(uv:U*V=1)(vu:V*U=1)(F:Letter→Col N)(w:List Letter):
    Matrix.trace (word (fun l=>U*F l*V) w)=Matrix.trace (word F w):=by
  rw [actual_word_conjugation U V uv vu,Matrix.trace_mul_comm (U*word F w) V,←Matrix.mul_assoc,vu,one_mul]
#print axioms actual_Z_rotation
#print axioms true_trace_charge
#print axioms true_colour_invariance
end AdS5CFT4.Moduli.STU.Cartan
