import AdS5CFT4.Moduli.TenS5ChiralTTGeometry
noncomputable section
namespace AdS5CFT4.Moduli.ChiralHermitianGram
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.TensorChiralSource (Slot6 sgn6)
open scoped BigOperators
abbrev AData:=ℕ→ℝ
def mask(S:Slot6):ℕ:=∑a∈S,2^a.val
def code(a b c:Axis):ℕ:=2^a.val+2^b.val+2^c.val
/-- Standard oriented triple alternating extension; complement Hodge
sign for ascending triple abc is (-1)^(a+b+c). -/
def ord(a b c:Axis):ℝ:=if a=b∨a=c∨b=c then 0 else
 (if b<a then -1 else 1)*(if c<a then -1 else 1)*(if c<b then -1 else 1)
def alpha(A:AData)(a b c:Axis):ℝ:=ord a b c*A (code a b c)
def beta(A:AData)(a b c:Axis):ℝ:=ord a b c*(-1:ℝ)^(a.val+b.val+c.val)*A (63-code a b c)
set_option maxRecDepth 5000 in
lemma actual_mask_complement:∀S:Slot6,mask Sᶜ=63-mask S:=by decide
set_option maxRecDepth 5000 in
lemma actual_mask_sorted:∀a b c:Axis,a<b→b<c→mask ({a,b,c}:Slot6)=code a b c:=by decide
set_option maxRecDepth 5000 in
lemma actual_hodge_sign:∀a b c:Axis,a<b→b<c→sgn6 ({a,b,c}:Slot6)ᶜ ({a,b,c}:Slot6)=(-1:ℤ)^(a.val+b.val+c.val):=by decide
lemma actual_sorted_binding(A:AData)(a b c:Axis)(hab:a<b)(hbc:b<c):
 alpha A a b c=A (mask ({a,b,c}:Slot6)) ∧
 beta A a b c=(sgn6 ({a,b,c}:Slot6)ᶜ ({a,b,c}:Slot6):ℝ)*A (mask ({a,b,c}:Slot6)ᶜ):=by
 have hac:=hab.trans hbc
 have O:ord a b c=1:=by unfold ord;simp [hab.ne,hac.ne,hbc.ne,not_lt_of_ge hab.le,not_lt_of_ge hac.le,not_lt_of_ge hbc.le]
 have C:=actual_mask_sorted a b c hab hbc
 have N:=actual_mask_complement ({a,b,c}:Slot6)
 have H:(sgn6 ({a,b,c}:Slot6)ᶜ ({a,b,c}:Slot6):ℝ)=(-1:ℝ)^(a.val+b.val+c.val):=by exact_mod_cast actual_hodge_sign a b c hab hbc
 rw [C] at N
 constructor
 · unfold alpha;rw [O,C,one_mul]
 · unfold beta;rw [O,one_mul,H,N]
/-- The twenty actual ascending triple slot masks. Euclidean form norm. -/
def masks:List ℕ:=[7,11,19,35,13,21,37,25,41,49,14,22,38,26,42,50,28,44,52,56]
def mag2(A:AData):ℝ:=(masks.map fun v=>(A v)^2).sum
def pairs:Finset (Axis×Axis):=univ.filter fun z=>z.1<z.2
def gram(A:AData)(a b:Axis):ℝ:=∑z∈pairs,(alpha A a z.1 z.2*alpha A b z.1 z.2+beta A a z.1 z.2*beta A b z.1 z.2)
#print axioms actual_mask_complement
#print axioms actual_mask_sorted
#print axioms actual_hodge_sign
#print axioms actual_sorted_binding
end AdS5CFT4.Moduli.ChiralHermitianGram
