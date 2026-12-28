import AdS5CFT4.SUSY.SurfaceSuperClosure
/-! The common central line is removed exactly as for ambient
psu(2,2|4). The simultaneous space/R rotation remains nonzero
in that quotient and commutes with the preserved supercharges.
In particular, we do not quotient two independent central lines
and accidentally lose the physical simultaneous SO(2). -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.Super.Surface

lemma jt_square:JT*JT=1:=by
 rw [JT,Matrix.diagonal_mul_diagonal]
 ext i j
 rcases i with i|i <;>rcases j with j|j <;>fin_cases i <;>fin_cases j <;>
 norm_num [tWeight,Matrix.one_apply]
lemma jf_square:JF*JF=1:=by
 rw [JF,Matrix.diagonal_mul_diagonal]
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [fWeight,Matrix.one_apply]
theorem rotation_charged:chargedEven rotation.a rotation.d:=by
 change JT*((Complex.I/2) • JT)=((Complex.I/2) • JT)*JT ∧
  JF*((Complex.I/2) • JF)=((Complex.I/2) • JF)*JF ∧
  (JT*((Complex.I/2) • JT)).trace=(JF*((Complex.I/2) • JF)).trace
 simp [Matrix.mul_smul,Matrix.smul_mul,jt_square,jf_square,Matrix.trace_smul,Matrix.trace_one,T4,S2,F4]
def surfaceRotation:SurfaceEven:=⟨rotation,rotation_charged⟩

theorem rotation_commuting_even(X:SurfaceEven):
 rotation.a*X.1.a-X.1.a*rotation.a=0 ∧ rotation.d*X.1.d-X.1.d*rotation.d=0:=by
 change ((Complex.I/2) • JT)*X.1.a-X.1.a*((Complex.I/2) • JT)=0 ∧
  ((Complex.I/2) • JF)*X.1.d-X.1.d*((Complex.I/2) • JF)=0
 simp [Matrix.smul_mul,Matrix.mul_smul,X.2.1,X.2.2.1]
theorem rotation_commuting_odd(B:SurfaceOdd):evenAction (proj rotation) B.val=0:=
 (centralizer_odd B.val).2 B.2

def ambientZero:RawEven:=⟨0,0,by simp [EvenReal]⟩
theorem rotation_not_central:proj rotation≠proj ambientZero:=by
 intro Hh
 rcases (projective_classes_equal _ _).mp Hh with ⟨c,hc,ha,hd⟩
 have h0:=congrArg (fun A:FMat=>A 0 0) hd
 have h2:=congrArg (fun A:FMat=>A 2 2) hd
 norm_num [rotation,ambientZero,JF,fWeight,Matrix.one_apply,Matrix.smul_apply] at h0 h2
 apply Complex.I_ne_zero
 calc
  Complex.I=Complex.I/2-(-(Complex.I/2)):=by ring
  _=c-c:=congrArg₂ (fun a b:ℂ=>a-b) h0 h2
  _=0:=sub_self _

theorem normalize_surface(X:SurfaceEven):chargedEven (normal X.1).1 (normal X.1).2:=by
 constructor
 · change JT*(X.1.a-traceMean X.1 • 1)=(X.1.a-traceMean X.1 • 1)*JT
   simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,X.2.1]
 constructor
 · change JF*(X.1.d-traceMean X.1 • 1)=(X.1.d-traceMean X.1 • 1)*JF
   simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,X.2.2.1]
 · change (JT*(X.1.a-traceMean X.1 • 1)).trace=(JF*(X.1.d-traceMean X.1 • 1)).trace
   simp [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_sub,jt_trace,jf_trace,X.2.2.2]

#print axioms rotation_charged
#print axioms rotation_not_central
#print axioms normalize_surface
end AdS5CFT4.SUSY.Super.Surface
