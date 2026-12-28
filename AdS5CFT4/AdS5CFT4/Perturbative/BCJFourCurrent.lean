import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-! # Literal four-gluon color and Lorentz cubic currents
Tree-level flat-space Yang–Mills Feynman tensors; all momenta incoming,
metric (+---), complex bilinear (not Hermitian) contractions. Overall
coupling, factors of i and propagator conventions are stripped. Four
gluon component of N=4 SYM uses these very same Yang–Mills vertices. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BCJFour
abbrev V := Fin 4 → ℂ
def dot (v w : V) : ℂ :=
  v 0*w 0-v 1*w 1-v 2*w 2-v 3*w 3

theorem dot_comm (v w : V) : dot v w=dot w v := by unfold dot;ring
@[simp] theorem dot_add (v w a : V) : dot (v+w) a=dot v a+dot w a := by
  simp [dot,Pi.add_apply];ring
@[simp] theorem dot_add_right (v w a : V) : dot a (v+w)=dot a v+dot a w := by
  rw [dot_comm a (v+w),dot_add,dot_comm v a,dot_comm w a]
@[simp] theorem dot_sub (v w a : V) : dot (v-w) a=dot v a-dot w a := by
  simp [dot,Pi.sub_apply];ring
@[simp] theorem dot_sub_right (v w a : V) : dot a (v-w)=dot a v-dot a w := by
  rw [dot_comm a (v-w),dot_sub,dot_comm v a,dot_comm w a]
@[simp] theorem dot_neg (v w : V) : dot (-v) w= -dot v w := by
  simp [dot,Pi.neg_apply];ring
@[simp] theorem dot_neg_right (v w : V) : dot v (-w)= -dot v w := by
  rw [dot_comm v (-w),dot_neg,dot_comm w v]
@[simp] theorem dot_smul (z : ℂ) (v w : V) : dot (z • v) w=z*dot v w := by
  simp [dot,Pi.smul_apply,smul_eq_mul];ring
@[simp] theorem dot_smul_right (z : ℂ) (v w : V) : dot w (z • v)=z*dot w v := by
  rw [dot_comm w (z • v),dot_smul,dot_comm v w]
@[simp] theorem dot_zero (v : V) : dot 0 v=0 := by simp [dot]
@[simp] theorem dot_zero_right (v : V) : dot v 0=0 := by rw [dot_comm,dot_zero]

/-- Contraction of the literal all-incoming 3-gluon tensor
η_{μν}(p−q)_ρ+η_{νρ}(q−r)_μ+η_{ρμ}(r−p)_ν
with external polarizations e,f. -/
def vertex (p q r e f : V) : V :=
  dot e f • (p-q)+dot e (q-r) • f+dot f (r-p) • e

def current (p q e f : V) : V :=
  dot e f • (p-q)+(2*dot e q) • f-(2*dot f p) • e

theorem transverse_vertex (p q e f : V) (he : dot e p=0) (hf : dot f q=0) :
    vertex p q (-(p+q)) e f=current p q e f := by
  funext i
  simp [vertex,current,he,hf,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
theorem current_antisymmetric (p q e f : V) :
    current q p f e= -current p q e f := by
  funext i
  simp [current,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,dot_comm f e]
  ring

/-- Real quartic Yang–Mills tensor in a fixed color commutator channel:
η_{ik}η_{jl}−η_{il}η_{jk}, evaluated on four polarizations. -/
def contact (e f g h : V) : ℂ := dot e g*dot f h-dot e h*dot f g

def cubic (p q r s e f g h : V) : ℂ :=
  dot (current p q e f) (current r s g h)

theorem cubic_expand (p q r s e f g h : V) :
    cubic p q r s e f g h=
    dot e f*dot g h*(dot p r-dot p s-dot q r+dot q s)+
    2*dot e f*(dot g s*(dot p h-dot q h)-dot h r*(dot p g-dot q g))+
    2*dot g h*(dot e q*(dot f r-dot f s)-dot f p*(dot e r-dot e s))+
    4*(dot e q*dot g s*dot f h-dot e q*dot h r*dot f g-
       dot f p*dot g s*dot e h+dot f p*dot h r*dot e g) := by
  simp only [cubic,current,dot_add,dot_add_right,dot_sub,dot_sub_right,
    dot_smul,dot_smul_right]
  ring

/-- Actual finite-color channel factors, for arbitrary finite rank. -/
abbrev M (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
def comm {N : ℕ} (A B : M N) : M N := A*B-B*A
def color {N : ℕ} (A B C D : M N) : ℂ :=
  (comm A B*comm C D).trace

theorem color_reassociate {N : ℕ} (A B C D : M N) :
    color A B C D=(comm (comm A B) C*D).trace := by
  change (comm A B*(C*D-D*C)).trace=
    ((comm A B*C-C*comm A B)*D).trace
  rw [mul_sub,sub_mul,Matrix.trace_sub,Matrix.trace_sub]
  rw [←Matrix.mul_assoc (comm A B) C D]
  rw [←Matrix.mul_assoc (comm A B) D C,Matrix.trace_mul_comm (comm A B*D) C,
    ←Matrix.mul_assoc C (comm A B) D]

theorem color_Jacobi {N : ℕ} (A B C D : M N) :
    color A B C D+color B C A D+color C A B D=0 := by
  rw [color_reassociate,color_reassociate,color_reassociate]
  rw [←Matrix.trace_add,←Matrix.trace_add,←add_mul,←add_mul]
  have E : comm (comm A B) C+comm (comm B C) A+comm (comm C A) B=0 := by
    unfold comm
    noncomm_ring
  simp [E]

end AdS5CFT4.Perturbative.BCJFour
#print axioms AdS5CFT4.Perturbative.BCJFour.transverse_vertex
#print axioms AdS5CFT4.Perturbative.BCJFour.color_Jacobi
