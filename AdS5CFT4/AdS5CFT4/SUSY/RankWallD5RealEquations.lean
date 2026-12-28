import AdS5CFT4.SUSY.RankWallClifford
/-! Real and imaginary spinor equations of the magnetized D5
kappa law in a local orthonormal frame. Skenderis--Taylor,
hep-th/0204054 Eqs.(4.16),(4.18),(4.19)--(4.23), c=0.
Here L=Γ₃Γ₄ and S=Γ₈Γ₉ are commuting bivectors with square −1.
The exact necessary and sufficient spinor gate is LS w=−w,
independent of the real flux q. Below the equation is left
unnormalized so there is no hidden division by a possibly zero
complex denominator. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.RankWall

def qId(q:ℝ):M32:=(q:ℂ) • 1
def qNorm(q:ℝ):ℂ:=(1+q^2:ℝ)
def rightReal(L S:M32)(q:ℝ):M32:=(qId q-L)*(S+qId q)
def rightImag(L S:M32)(q:ℝ):M32:=(qId q+L)*(S-qId q)
lemma qNorm_nonzero(q:ℝ):qNorm q≠0:=by
 unfold qNorm
 exact_mod_cast (show (1+q^2:ℝ)≠0 by positivity)
lemma real_expand(L S:M32)(q:ℝ):
 rightReal L S q=(q:ℂ) • S+((q:ℂ)^2) • 1-L*S-(q:ℂ) • L:=by
 unfold rightReal qId
 simp only [sub_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_add,smul_smul]
 module
lemma imag_expand(L S:M32)(q:ℝ):
 rightImag L S q=(q:ℂ) • S-((q:ℂ)^2) • 1+L*S-(q:ℂ) • L:=by
 unfold rightImag qId
 simp only [add_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_sub,smul_smul]
 module
lemma S_eq_L(L S:M32)(hL:L*L= -1)(w:V32)(h:(L*S) *ᵥ w= -w):
 S *ᵥ w=L *ᵥ w:=by
 have E:=congrArg (fun x:V32=>L *ᵥ x) h
 rw [Matrix.mulVec_mulVec,←mul_assoc,hL,neg_mul,one_mul,Matrix.neg_mulVec,Matrix.mulVec_neg,neg_inj] at E
 exact E
theorem real_equations_iff(L S:M32)(hL:L*L= -1)(q:ℝ)(w:V32):
 rightReal L S q *ᵥ w=qNorm q • w ∧
 rightImag L S q *ᵥ w= -(qNorm q • w)↔(L*S) *ᵥ w= -w:=by
 rw [real_expand,imag_expand]
 simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
 have Q:qNorm q=1+(q:ℂ)^2:=by simp [qNorm]
 constructor
 · rintro ⟨E,F⟩
   have H:(2:ℂ) • ((L*S) *ᵥ w+w)=0:=by
    calc
     _=((q:ℂ) • (S *ᵥ w)-(q:ℂ)^2 • w+(L*S) *ᵥ w-(q:ℂ) • (L *ᵥ w))-
       ((q:ℂ) • (S *ᵥ w)+(q:ℂ)^2 • w-(L*S) *ᵥ w-(q:ℂ) • (L *ᵥ w))+
        (2:ℂ) • (qNorm q • w):=by
          rw [Q];module
     _=0:=by rw [F,E];module
   exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp H).resolve_left (by norm_num))
 · intro H
   have E:=S_eq_L L S hL w H
   rw [H,E,Q,add_smul,one_smul]
   constructor <;>module

lemma realOp_one:realOperator (1:M32):=by intro v;rw [Matrix.one_mulVec,Matrix.one_mulVec]
lemma realOp_neg{A:M32}(h:realOperator A):realOperator (-A):=by
 intro v;rw [Matrix.neg_mulVec,show majoranaC (-(A *ᵥ v))= -(majoranaC (A *ᵥ v)) by
   rw [←neg_one_smul ℂ,majoranaC_smul];simp,h,Matrix.neg_mulVec]
lemma realOp_sub{A B:M32}(ha:realOperator A)(hb:realOperator B):realOperator (A-B):=by
 rw [sub_eq_add_neg];exact realOp_add ha (realOp_neg hb)
lemma rightReal_real(L S:M32)(hL:realOperator L)(hS:realOperator S)(q:ℝ):realOperator (rightReal L S q):=
 realOp_mul (realOp_sub (realOp_real_smul q 1 realOp_one) hL) (realOp_add hS (realOp_real_smul q 1 realOp_one))
lemma rightImag_real(L S:M32)(hL:realOperator L)(hS:realOperator S)(q:ℝ):realOperator (rightImag L S q):=
 realOp_mul (realOp_add (realOp_real_smul q 1 realOp_one) hL) (realOp_sub hS (realOp_real_smul q 1 realOp_one))

lemma real_complex_separate(u v a b:V32)
 (hu:majoranaC u=u)(hv:majoranaC v=v)(ha:majoranaC a=a)(hb:majoranaC b=b):
 u+Complex.I • v=a+Complex.I • b↔u=a∧v=b:=by
 constructor
 · intro E
   have F:=congrArg majoranaC E
   rw [majoranaC_add,majoranaC_add,majoranaC_smul,majoranaC_smul,hu,hv,ha,hb,
     show star Complex.I= -Complex.I by simp,neg_smul,neg_smul] at F
   have H:(2:ℂ) • u=(2:ℂ) • a:=by
    calc
     _=(u+Complex.I • v)+(u-(Complex.I • v)):=by module
     _=(a+Complex.I • b)+(a-(Complex.I • b)):=by
      rw [E]; exact congrArg (fun x=>a+Complex.I • b+x) (by simpa only [sub_eq_add_neg] using F)
     _=_:=by module
   have U:=smul_right_injective V32 (by norm_num : (2:ℂ)≠0) H
   have V:Complex.I • v=Complex.I • b:=by rw [U] at E;exact add_left_cancel E
   exact ⟨U,smul_right_injective V32 Complex.I_ne_zero V⟩
 · rintro ⟨rfl,rfl⟩;rfl

#print axioms real_equations_iff
#print axioms real_complex_separate
end AdS5CFT4.SUSY.IIBSpin.RankWall
