import AdS5CFT4.Protected.GravitinoClifford
import AdS5CFT4.SUSY.SchurIIBHarmonicJet
/-! Actual 10d chiral Rarita–Schwinger Clifford products for an
external vector-spinor on the product frame. Independent original
IIB quadratic action: Arutyunov–Frolov hep-th/9811106v3 (5.6),
Γ^{MNP}(∇_N ψ_P+i F'₅·Γ Γ_N ψ_P/(4·5!)),
F'=Fphys/4 in their physical background convention.
The supercovariant RR action below is the already verified physical
gravitino coefficient, not the dilatino mass equation. Internal
vector components are set to zero as a selected ansatz, not claimed
to be a valid gauge for every 10d solution. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex
open scoped BigOperators
abbrev TenI:=I⊕I
def tenGam:TenI→M32:=Sum.elim GA GS
def tenThree(a b c:TenI):M32:=if a=b∨a=c∨b=c then 0 else tenGam a*tenGam b*tenGam c
lemma right_add(u v:V16):right (u+v)=right u+right v:=by ext p;cases p<;>simp [right]
lemma right_zero:right (0:V16)=0:=by ext p;cases p<;>simp [right]
lemma right_smul(z:ℂ)(v:V16):right (z • v)=z • right v:=by ext p;cases p<;>simp [right]
lemma right_neg(v:V16):right (-v)= -right v:=by ext p;cases p<;>simp [right]
lemma right_tens_sum_a{J:Type*}(s:Finset J)(u:V4)(v:J→V4):
 (∑i∈s,right (tens u (v i)))=right (tens u (∑i∈s,v i)):=by
 ext p;rcases p with p|p<;>simp [right,tens,Finset.sum_apply,mul_sum]
lemma right_tens_sum_s{J:Type*}(s:Finset J)(u:J→V4)(v:V4):
 (∑i∈s,right (tens (u i) v))=right (tens (∑i∈s,u i) v):=by
 ext p;rcases p with p|p<;>simp [right,tens,Finset.sum_apply,sum_mul]
lemma right_tens_add_a(u v w:V4):right (tens u (v+w))=right (tens u v)+right (tens u w):=by
 ext p;rcases p with p|p<;>simp [right,tens,mul_add]
lemma right_tens_add_s(u v w:V4):right (tens (u+v) w)=right (tens u w)+right (tens v w):=by
 ext p;rcases p with p|p<;>simp [right,tens,add_mul]
lemma right_tens_zero_a(u:V4):right (tens u 0)=0:=by ext p;cases p<;>simp [right,tens]
lemma right_tens_zero_s(v:V4):right (tens 0 v)=0:=by ext p;cases p<;>simp [right,tens]
lemma right_tens_injective(u v:V4)(hu:u≠0):right (tens u v)=0↔v=0:=by
 constructor
 · intro H
   obtain ⟨i,hi⟩:∃i,u i≠0:=by by_contra! N;apply hu;ext j;exact N j
   ext j
   have E:=congrFun H (Sum.inr (i,j))
   change u i*v j=0 at E
   exact (mul_eq_zero.mp E).resolve_left hi
 · rintro rfl;exact right_tens_zero_a u
theorem triple_AAA(a b c:I)(u v:V4):
 tenThree (Sum.inl a) (Sum.inl b) (Sum.inl c) *ᵥ left (tens u v)=
 right (tens u (gamma3 a b c *ᵥ v)):=by
 unfold tenThree gamma3
 by_cases H:a=b∨a=c∨b=c
 · simp [H,Matrix.zero_mulVec,right_tens_zero_a]
 · simp only [Sum.inl.injEq,if_neg H,tenGam,Sum.elim_inl,GA]
   simp only [←Matrix.mulVec_mulVec,oddA_left,oddA_right]
theorem triple_ASA(a b c:I)(u v:V4):
 tenThree (Sum.inl a) (Sum.inr b) (Sum.inl c) *ᵥ left (tens u v)=
 Complex.I • right (tens (τ b *ᵥ u) (gamma2 a c *ᵥ v)):=by
 unfold tenThree gamma2
 by_cases H:a=c
 · subst c;simp [Matrix.zero_mulVec,right_tens_zero_a]
 · simp only [Sum.inl.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,false_or,or_false,if_neg H,tenGam,Sum.elim_inl,Sum.elim_inr,GA,GS]
   simp only [←Matrix.mulVec_mulVec,oddA_left,oddS_right,Matrix.mulVec_smul]
theorem triple_SAA(a b c:I)(u v:V4):
 tenThree (Sum.inr a) (Sum.inl b) (Sum.inl c) *ᵥ left (tens u v)=
 (-Complex.I) • right (tens (τ a *ᵥ u) (gamma2 b c *ᵥ v)):=by
 unfold tenThree gamma2
 by_cases H:b=c
 · subst c;simp [Matrix.zero_mulVec,right_tens_zero_a]
 · simp only [Sum.inl.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,false_or,or_false,if_neg H,tenGam,Sum.elim_inl,Sum.elim_inr,GA,GS]
   simp only [←Matrix.mulVec_mulVec,oddA_left,oddA_right,oddS_left]
def tau2(a b:I):M:=if a=b then 0 else τ a*τ b
theorem triple_SSA(a b c:I)(u v:V4):
 tenThree (Sum.inr a) (Sum.inr b) (Sum.inl c) *ᵥ left (tens u v)=
 right (tens (tau2 a b *ᵥ u) (ga c *ᵥ v)):=by
 unfold tenThree tau2
 by_cases H:a=b
 · subst b;simp [Matrix.zero_mulVec,right_tens_zero_s]
 · simp only [Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,false_or,or_false,if_neg H,tenGam,Sum.elim_inl,Sum.elim_inr,GA,GS]
   simp only [←Matrix.mulVec_mulVec,oddA_left,oddS_right,Matrix.mulVec_smul,oddS_left,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
lemma killA_read{L:ℝ}(hL:0<L)(i:I)(u v dv:V4):
 killA L i u v dv=left (tens u (dv-(1/(2*(L:ℂ))) • (gLower i *ᵥ v))):=by
 rw [killA,rr_A_action i u v hL,smul_smul]
 ext p;rcases p with p|p<;>simp [left,tens,sub_mul,mul_sub,mul_assoc,mul_left_comm,mul_comm]<;>ring <;>simp
lemma killS_read{L:ℝ}(hL:0<L)(i:I)(u v du:V4):
 killS L i u v du=left (tens (du+(Complex.I/(2*(L:ℂ))) • (τ i *ᵥ u)) v):=by
 rw [killS,rr_S_action i u v hL,smul_smul]
 ext p;rcases p with p|p<;>simp [left,tens,add_mul,mul_add,mul_assoc,mul_left_comm,mul_comm]<;>ring <;>simp
abbrev VectorSpin:=I→V4
abbrev VectorJet:=I→I→V4
def tenExternal(L:ℝ)(u:V4)(S:VectorSpin)(ψ:VectorSpin)(A:VectorJet)(a:I):V32:=
 (∑b:I,∑c:I,tenThree (Sum.inl a) (Sum.inl b) (Sum.inl c) *ᵥ killA L b u (ψ c) (A b c))+
 (∑i:I,∑c:I,tenThree (Sum.inl a) (Sum.inr i) (Sum.inl c) *ᵥ killS L i u (ψ c) (S i))
def tenInternal(L:ℝ)(u:V4)(S:VectorSpin)(ψ:VectorSpin)(A:VectorJet)(a:I):V32:=
 (∑b:I,∑c:I,tenThree (Sum.inr a) (Sum.inl b) (Sum.inl c) *ᵥ killA L b u (ψ c) (A b c))+
 (∑i:I,∑c:I,tenThree (Sum.inr a) (Sum.inr i) (Sum.inl c) *ᵥ killS L i u (ψ c) (S i))
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.triple_AAA
#print axioms AdS5CFT4.Protected.Gravitino.triple_ASA
#print axioms AdS5CFT4.Protected.Gravitino.triple_SAA
#print axioms AdS5CFT4.Protected.Gravitino.triple_SSA
#print axioms AdS5CFT4.Protected.Gravitino.killA_read
#print axioms AdS5CFT4.Protected.Gravitino.killS_read
