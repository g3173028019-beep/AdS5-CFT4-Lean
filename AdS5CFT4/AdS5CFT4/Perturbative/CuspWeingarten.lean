import AdS5CFT4.Perturbative.CuspNormalJets

/-! # The actual induced connection of the homogeneous null cusp

Differentiate the full adapted frame in ambient coordinates, not just its point.
In the orthonormal tangent basis the AdS projection of the second derivative
is +N in one direction and −N in the other; all off-diagonal derivatives
vanish. This is the opposing pair of boosts in the pulled spin connection. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp.Q
open Real Penrose CircularString
set_option linter.unusedSimpArgs false

def dsframe (s y p n a b : ℝ) :=
 basis s y (a/2) (a/2) (p+n) 0 0
def dyframe (s y p n a b : ℝ) :=
 basis s y (b/2) (-b/2) 0 (p-n) 0

theorem frame_jets (s y p n a b : ℝ) (h : V 2) (i : Fin 6) :
    HasDerivAt (fun u=>read6 (basis u y p n a b h) i) (read6 (dsframe s y p n a b) i) s ∧
    HasDerivAt (fun u=>read6 (basis s u p n a b h) i) (read6 (dyframe s y p n a b) i) y :=by
  have A:=(((hasDerivAt_id' s).neg.exp.const_mul rad).mul_const (p+n-a))
  have B:=((Real.hasDerivAt_exp s).const_mul rad).mul_const (p+n+a)
  have C:=(((Real.hasDerivAt_cosh y).const_mul (p-n)).add ((Real.hasDerivAt_sinh y).const_mul b)).const_mul rad
  have D:=(((Real.hasDerivAt_sinh y).const_mul (p-n)).add ((Real.hasDerivAt_cosh y).const_mul b)).const_mul rad
  fin_cases i <;>constructor <;> simp [read6,basis,dsframe,dyframe]
  · convert A using 1 <;> first | rfl | (simp [rad_pos.ne'] <;>ring)
  · rw [show b/2+ -b/2=0 by ring,mul_zero];exact hasDerivAt_const y _
  · convert B using 1 <;> first | rfl | (simp [rad_pos.ne'] <;>ring)
  · rw [show b/2+ -b/2=0 by ring,mul_zero];exact hasDerivAt_const y _
  · exact hasDerivAt_const s _
  · convert C using 1 <;> first | rfl | (simp [rad_pos.ne'] <;>ring)
  · exact hasDerivAt_const s _
  · convert D using 1 <;> first | rfl | (simp [rad_pos.ne'] <;>ring)
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const y _
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const y _

def E1 (s y : ℝ) :=basis s y 0 0 (1/rad) 0 0
def E2 (s y : ℝ) :=basis s y 0 0 0 (1/rad) 0
def N (s y : ℝ) :=basis s y 0 1 0 0 0
def F (s y : ℝ) :=basis s y 1 0 0 0 0

theorem orthogonal (s y : ℝ) :
    amb (E1 s y) (E1 s y)=1 ∧ amb (E2 s y) (E2 s y)=1 ∧ amb (E1 s y) (E2 s y)=0 ∧
    amb (N s y) (N s y)= -1 ∧ amb (F s y) (N s y)=0 :=by
  have r : (1/rad)^2=2 :=by rw [div_pow,rad_sq];norm_num
  simp [E1,E2,F,N,basis_pair,dot,←sq] <;>field_simp [rad_pos.ne'] <;>nlinarith [rad_sq]

theorem boosts (s y : ℝ) (i : Fin 6) :
    (1/rad)*read6 (dsframe s y 0 0 (1/rad) 0) i-read6 (F s y) i =read6 (N s y) i ∧
    (1/rad)*read6 (dyframe s y 0 0 0 (1/rad)) i-read6 (F s y) i = -read6 (N s y) i ∧
    read6 (dsframe s y 0 0 0 (1/rad)) i=0 ∧ read6 (dyframe s y 0 0 (1/rad) 0) i=0 :=by
  have inv : rad⁻¹=2*rad:=by field_simp [rad_pos.ne'];linear_combination -2*rad_sq
  have r3 : rad^3=rad/2:=by linear_combination rad*rad_sq
  fin_cases i <;>simp [read6,dsframe,dyframe,basis,F,N,rad_pos.ne',one_div,inv] <;>ring_nf <;> simp [r3] <;>ring

end AdS5CFT4.Perturbative.NullCusp.Q
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.boosts
