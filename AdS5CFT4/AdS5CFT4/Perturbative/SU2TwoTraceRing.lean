import AdS5CFT4.Perturbative.BMNRankTwo
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Actual rank-two traceless holomorphic trace algebra

For two complex traceless 2×2 matrices, arbitrary words reduce by the true
Cayley–Hamilton and polarized identities to the scalar, X, Z, XZ frame.
All traces are polynomials in A=Tr X², B=Tr XZ, C=Tr Z². Unlike freely
postulated trace coordinates, these three values vary independently on actual
noncommuting matrices. The commuting restriction is a separate next step. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU2Trace
open Matrix
set_option linter.unusedSimpArgs false
abbrev M := Mat (Fin 2) ℂ

def a (X:M) := (X^2).trace
def b (X Z:M) := (X*Z).trace
def c (Z:M) := (Z^2).trace

theorem square_identity (X:M) (h:X.trace=0) : X^2=(a X/2) • (1:M) := by
  have H:=BMN.RankTwo.traceless_square X h
  have E:a X/2= -X.det:=by rw [a,H];simp [trace_smul] <;> ring
  rw [E]
  exact H

theorem mixed_identity (X Z:M) (hX:X.trace=0) (hZ:Z.trace=0) :
    Z*X=b X Z • (1:M)-X*Z := by
  have dX:X 1 1= -X 0 0:=by
    have E:X 0 0+X 1 1=0:=by simpa [Matrix.trace,Fin.sum_univ_two] using hX
    linear_combination E
  have dZ:Z 1 1= -Z 0 0:=by
    have E:Z 0 0+Z 1 1=0:=by simpa [Matrix.trace,Fin.sum_univ_two] using hZ
    linear_combination E
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [b,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,dX,dZ] <;> ring

abbrev P3 := MvPolynomial (Fin 3) ℂ
def A : P3 := MvPolynomial.X 0
def B : P3 := MvPolynomial.X 1
def C : P3 := MvPolynomial.X 2

def evalRing (X Z:M) : P3→+*ℂ :=
  MvPolynomial.eval ![a X,b X Z,c Z]

@[simp] theorem eA (X Z:M) : evalRing X Z A=a X:=by simp [evalRing,A]
@[simp] theorem eB (X Z:M) : evalRing X Z B=b X Z:=by simp [evalRing,B]
@[simp] theorem eC (X Z:M) : evalRing X Z C=c Z:=by simp [evalRing,C]
@[simp] theorem eHalf (X Z:M) : evalRing X Z (MvPolynomial.C (1/2:ℂ))=1/2:=by simp [evalRing]

abbrev Frame := Fin 4→P3

def pushX (p:Frame) : Frame := ![p 1*A*MvPolynomial.C (1/2:ℂ),p 0,p 3*A*MvPolynomial.C (1/2:ℂ),p 2]
def pushZ (p:Frame) : Frame := ![p 1*B+p 2*C*MvPolynomial.C (1/2:ℂ),
  -p 3*C*MvPolynomial.C (1/2:ℂ),p 0+p 3*B,-p 1]

def readFrame (X Z:M) (p:Frame) : M :=
  evalRing X Z (p 0) • 1+evalRing X Z (p 1) • X+
    evalRing X Z (p 2) • Z+evalRing X Z (p 3) • (X*Z)

theorem pushX_actual (X Z:M) (hX:X.trace=0) (p:Frame) :
    X*readFrame X Z p=readFrame X Z (pushX p) := by
  have e:=square_identity X hX
  have e2:X*X=(a X/2) • (1:M):=by rw [←pow_two,e]
  have e3:X*(X*Z)=(a X/2) • Z:=by rw [←Matrix.mul_assoc,e2,Matrix.smul_mul,one_mul]
  simp only [readFrame,pushX,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    map_mul,eA,eHalf,mul_add,Matrix.mul_smul,mul_one,e2,e3,smul_smul]
  ext i j
  simp [evalRing,A,div_eq_mul_inv]
  ring

theorem pushZ_actual (X Z:M) (hX:X.trace=0) (hZ:Z.trace=0) (p:Frame) :
    Z*readFrame X Z p=readFrame X Z (pushZ p) := by
  have s:=square_identity Z hZ
  have z2:Z*Z=(c Z/2) • (1:M):=by rw [←pow_two,s];rfl
  have xz:=mixed_identity X Z hX hZ
  have zxz:Z*(X*Z)=b X Z • Z-(c Z/2) • X:=by
    rw [←Matrix.mul_assoc,xz,sub_mul,Matrix.smul_mul,one_mul,Matrix.mul_assoc,z2,Matrix.mul_smul,mul_one]
  simp only [readFrame,pushZ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    map_mul,map_add,map_neg,eB,eC,eHalf,mul_add,Matrix.mul_smul,mul_one,z2,zxz,xz,smul_sub,smul_smul,add_smul,neg_smul]
  ext i j
  simp [div_eq_mul_inv]
  ring

def reduce : Word→Frame
  | []=>![1,0,0,0]
  | f::w=>if f then pushZ (reduce w) else pushX (reduce w)

theorem actual_word (X Z:M) (hX:X.trace=0) (hZ:Z.trace=0) (w:Word) :
    valueWord X Z w=readFrame X Z (reduce w) := by
  induction w with
  | nil=>simp [valueWord,readFrame,reduce]
  | cons f w ih=>
    cases f
    · simpa [valueWord,reduce,ih] using pushX_actual X Z hX (reduce w)
    · simpa [valueWord,reduce,ih] using pushZ_actual X Z hX hZ (reduce w)

def tracePolynomial (w:Word) : P3 := 2*(reduce w 0)+B*(reduce w 3)

theorem actual_trace (X Z:M) (hX:X.trace=0) (hZ:Z.trace=0) (w:Word) :
    readAt X Z (obs w)=evalRing X Z (tracePolynomial w) := by
  rw [obs_at,actual_word X Z hX hZ]
  simp [readFrame,tracePolynomial,hX,hZ,trace_add,trace_smul,smul_eq_mul,b,evalRing,B]
  ring

theorem actual_multitrace (X Z:M) (hX:X.trace=0) (hZ:Z.trace=0) (ws:List Word) :
    readAt X Z ((ws.map obs).prod)=evalRing X Z ((ws.map tracePolynomial).prod) := by
  induction ws with
  | nil=>simp
  | cons w ws ih=>simp [actual_trace X Z hX hZ w,ih]

/-- All three trace coordinates are realized, including the isotropic A=0
patch (where diagonalizing a nilpotent X would be incorrect). -/
theorem surj_ABC (u v w:ℂ) : ∃ X Z:M,X.trace=0∧Z.trace=0∧a X=u∧b X Z=v∧c Z=w := by
  by_cases h:u=0
  · by_cases h1:v=0
    · obtain ⟨s,hs⟩:=IsAlgClosed.exists_pow_nat_eq (w/2:ℂ) zero_lt_two
      refine ⟨0,!![s,0;0,-s],by simp,?_,?_,?_,?_⟩
      all_goals norm_num [a,b,c,h,h1,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,pow_two] <;> linear_combination 2*hs
    · refine ⟨!![0,1;0,0],!![0,w/(2*v);v,0],?_,?_,?_,?_,?_⟩
      all_goals norm_num [a,b,c,h,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,pow_two] <;> field_simp [h1] <;> ring
  · obtain ⟨s,hs⟩:=IsAlgClosed.exists_pow_nat_eq (u/2:ℂ) zero_lt_two
    have s0:s≠0:=by
      intro s0;rw [s0] at hs;norm_num at hs
      apply h;linear_combination -2*hs
    let t:=v/(2*s)
    refine ⟨!![s,0;0,-s],!![t,1;w/2-t^2,-t],?_,?_,?_,?_,?_⟩
    · norm_num [Matrix.trace,Fin.sum_univ_two]
    · norm_num [Matrix.trace,Fin.sum_univ_two]
    · norm_num [a,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,pow_two]
      linear_combination 2*hs
    · unfold t
      norm_num [b,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
      field_simp [s0] <;> ring
    · norm_num [c,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,pow_two] <;> ring

theorem no_trace_relation (p:P3) (h:∀ X Z:M,X.trace=0→Z.trace=0→evalRing X Z p=0) : p=0 := by
  apply MvPolynomial.funext
  intro z
  obtain ⟨X,Z,hX,hZ,A,B,C⟩:=surj_ABC (z 0) (z 1) (z 2)
  have E:(![a X,b X Z,c Z]:Fin 3→ℂ)=z:=by funext i;fin_cases i <;>simp [A,B,C]
  have H:=h X Z hX hZ
  simpa [evalRing,E] using H

end AdS5CFT4.Perturbative.SU2Trace
#print axioms AdS5CFT4.Perturbative.SU2Trace.actual_multitrace
#print axioms AdS5CFT4.Perturbative.SU2Trace.no_trace_relation
