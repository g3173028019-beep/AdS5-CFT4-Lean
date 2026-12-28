import AdS5CFT4.SUSY.DGRTClifford

/-! The actual conformal Killing parameter on flat R⁴ restricted
to the unit sphere, ε(x)=s+Γ(x)c. Universal DGRT supersymmetry
means vanishing of the literal local Wilson variation for every
unit x and every real tangent t. Antipodal points separate the
odd/even terms. The odd term is exactly the three cyclic
bivector conditions, and the even term follows without a new
SUSY assumption by the Euclidean Clifford identities. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DGRT
open IIBSpin

def wave(x:X)(s c:V):V:=s+xs x *ᵥ c
def variation(x t:X)(s c:V):V:=(Complex.I • xs t+rs (cross x t))*ᵥ wave x s c
def oddPart(x t:X)(s c:V):V:=Complex.I • ((xs t*xs x)*ᵥ c)+rs (cross x t)*ᵥ s
def evenPart(x t:X)(s c:V):V:=Complex.I • (xs t*ᵥ s)+(rs (cross x t)*xs x)*ᵥ c
lemma actual_expand(x t:X)(s c:V):variation x t s c=oddPart x t s c+evenPart x t s c:=by
 unfold variation wave oddPart evenPart
 simp only [Matrix.add_mulVec,Matrix.mulVec_add,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,smul_add]
 abel
lemma odd_flip(x t:X)(s c:V):oddPart (-x) t s c= -oddPart x t s c:=by
 simp [oddPart,xs_neg,cross_neg,rs_neg,Matrix.neg_mulVec,mul_neg,smul_neg,add_comm]
lemma even_flip(x t:X)(s c:V):evenPart (-x) t s c=evenPart x t s c:=by
 simp [evenPart,xs_neg,cross_neg,rs_neg]

def universal(s c:V):Prop:=∀x t:X,dot x x=1→dot x t=0→variation x t s c=0
lemma necessary_odd {s c:V}(h:universal s c){x t:X}(hx:dot x x=1)(ht:dot x t=0):
 oddPart x t s c=0:=by
 have P:=h x t hx ht
 have N:=h (-x) t (by rw [dot_self_neg,hx]) (by rw [dot_neg,ht,neg_zero])
 rw [actual_expand] at P N
 rw [odd_flip,even_flip] at N
 have D: (2:ℂ) • oddPart x t s c=0:=by
  rw [two_smul]
  rw [show oddPart x t s c+oddPart x t s c=
     (oddPart x t s c+evenPart x t s c)-(-oddPart x t s c+evenPart x t s c) by abel,P,N,sub_zero]
 exact (smul_eq_zero.mp D).resolve_left (by norm_num)

/-- General algebraic implication using true matrix action. -/
lemma even_of_odd {A T B:M32}{s c:V}{n:ℂ}
 (sqT:T*T=n • (1:M32))(sqB:B*B=n • (1:M32))
 (anti:T*B= -(B*T))
 (nzero:n≠0)
 (h:Complex.I • ((T*A)*ᵥ c)+B*ᵥ s=0):
 Complex.I • (T*ᵥ s)+(B*A)*ᵥ c=0:=by
 have E:=congrArg (fun v:V=>B*ᵥ v) h
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_zero,Matrix.mulVec_mulVec,sqB,Matrix.smul_mulVec,Matrix.one_mulVec] at E
 have E':Complex.I • ((B*T*A)*ᵥ c)+n • s=0:=by
  simpa only [mul_assoc] using E
 have F:=congrArg (fun v:V=>T*ᵥ v) E'
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_zero,Matrix.mulVec_mulVec] at F
 have H:T*(B*T*A)= -(n • (B*A)):=by
  calc
   T*(B*T*A)=(T*B)*(T*A):=by simp [mul_assoc]
   _= -(B*(T*T)*A):=by rw [anti];simp [mul_assoc]
   _= -(n • (B*A)):=by rw [sqT];simp [mul_smul_comm,smul_mul_assoc]
 rw [H,Matrix.neg_mulVec,Matrix.smul_mulVec] at F
 have F':n • (Complex.I • (T*ᵥ s)+(B*A)*ᵥ c)=0:=by
  have J:=congrArg (fun v:V=>Complex.I • v) F
  simp only [smul_add,smul_neg,smul_smul,smul_zero] at J
  rw [show Complex.I*(Complex.I*n)= -n by rw [←mul_assoc,Complex.I_mul_I,neg_one_mul]] at J
  simp only [neg_smul,neg_neg] at J
  rw [smul_add,smul_smul]
  simpa [mul_comm,add_comm] using J
 exact (smul_eq_zero.mp F').resolve_left nzero

lemma dot_nonzero {t:X}(h:t≠0):dot t t≠0:=by
 intro ht;apply h
 have E0:t 0=0:=by unfold dot at ht;nlinarith [sq_nonneg (t 1),sq_nonneg (t 2)]
 have E1:t 1=0:=by unfold dot at ht;nlinarith [sq_nonneg (t 0),sq_nonneg (t 2)]
 have E2:t 2=0:=by unfold dot at ht;nlinarith [sq_nonneg (t 0),sq_nonneg (t 1)]
 funext i;fin_cases i <;> assumption

theorem tangent_even {x t:X}{s c:V}(hx:dot x x=1)(ht:dot x t=0)
 (h:oddPart x t s c=0):evenPart x t s c=0:=by
 by_cases H:t=0
 · subst t
   have E:cross x 0=0:=by funext i;fin_cases i <;> simp [cross]
   simp [evenPart,E,xs,rs]
 · have S:=rs_sq (cross x t)
   rw [cross_norm,hx,ht,one_mul,zero_pow (by decide:2≠0),sub_zero] at S
   exact even_of_odd (xs_sq t) S (xr_anti t (cross x t))
      (by exact_mod_cast dot_nonzero H) h

def seed(s c:V):Prop:=
 Complex.I • ((G 2*G 1)*ᵥ c)+R 0*ᵥ s=0 ∧
 Complex.I • ((G 0*G 2)*ᵥ c)+R 1*ᵥ s=0 ∧
 Complex.I • ((G 1*G 0)*ᵥ c)+R 2*ᵥ s=0

lemma tangent_odd {x t:X}{s c:V}(ht:dot x t=0)(h:seed s c):oddPart x t s c=0:=by
 rcases h with ⟨H0,H1,H2⟩
 unfold oddPart
 rw [actual_tangent_product,ht]
 simp only [Complex.ofReal_zero,zero_smul,zero_add,rs,Fin.sum_univ_three,Matrix.add_mulVec,Matrix.smul_mulVec,smul_add,smul_smul]
 have E0:=congrArg (fun v:V=>(cross x t 0:ℂ) • v) H0
 have E1:=congrArg (fun v:V=>(cross x t 1:ℂ) • v) H1
 have E2:=congrArg (fun v:V=>(cross x t 2:ℂ) • v) H2
 simp only [smul_add,smul_smul,smul_zero] at E0 E1 E2
 rw [mul_comm Complex.I (cross x t 0:ℂ),mul_comm Complex.I (cross x t 1:ℂ),mul_comm Complex.I (cross x t 2:ℂ)]
 calc
  _ = ((cross x t 0:ℂ)*Complex.I) • ((G 2*G 1)*ᵥ c)+(cross x t 0:ℂ) • (R 0*ᵥ s)+
       (((cross x t 1:ℂ)*Complex.I) • ((G 0*G 2)*ᵥ c)+(cross x t 1:ℂ) • (R 1*ᵥ s))+
       (((cross x t 2:ℂ)*Complex.I) • ((G 1*G 0)*ᵥ c)+(cross x t 2:ℂ) • (R 2*ᵥ s)):=by abel
  _=0:=by rw [E0,E1,E2];simp

theorem universal_iff_seed(s c:V):universal s c↔seed s c:=by
 constructor
 · intro h
   have A:=necessary_odd h (x:=e 1) (t:=e 2) (by norm_num [dot,e]) (by norm_num [dot,e])
   have B:=necessary_odd h (x:=e 2) (t:=e 0) (by norm_num [dot,e]) (by norm_num [dot,e])
   have C:=necessary_odd h (x:=e 0) (t:=e 1) (by norm_num [dot,e]) (by norm_num [dot,e])
   have A':cross (e 1) (e 2)=e 0:=by funext i;fin_cases i <;> norm_num [cross,e]
   have B':cross (e 2) (e 0)=e 1:=by funext i;fin_cases i <;> norm_num [cross,e]
   have C':cross (e 0) (e 1)=e 2:=by funext i;fin_cases i <;> norm_num [cross,e]
   simp only [oddPart,xs_e,A',B',C',rs_e] at A B C
   exact ⟨A,B,C⟩
 · intro h x t hx ht
   have O:=tangent_odd ht h
   rw [actual_expand,O,tangent_even hx ht O,add_zero]
#print axioms actual_expand
#print axioms necessary_odd
#print axioms tangent_even
#print axioms universal_iff_seed
end AdS5CFT4.SUSY.DGRT
