import AdS5CFT4.SUSY.MultiSymTraceDictionary
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.Sigma

/-! Exact finite-color normal ordering of polarized traces.
An auxiliary word of length n labels exponent triples, not additional
colors. A genuinely injective coloring of those n slots distinguishes
all occupied color positions. Multiplication by a single trace either
adds a new color or hits exactly one existing slot. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.MultiSym

def injMoment(N n:ℕ)(b:Fin n→Grade):Poly N:=
 ∑e:(Fin n↪Fin N),∏j:Fin n,rowMono (b j) (e j)

def extendEquiv(N n:ℕ):
 (Fin (n+1)↪Fin N)≃Σe:(Fin n↪Fin N),{i:Fin N//i∉Set.range e} where
 toFun e:=⟨Fin.Embedding.tail e,⟨e 0,by
  rintro ⟨j,h⟩
  have E:e j.succ=e 0:=h
  exact Fin.succ_ne_zero j (e.injective E)⟩⟩
 invFun z:=Fin.Embedding.cons z.1 z.2.property
 left_inv e:=by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i <;> rfl
 right_inv :=by
  rintro ⟨e,i⟩
  cases i
  rfl

lemma injMoment_extend(N n:ℕ)(a:Grade)(b:Fin n→Grade):
 injMoment N (n+1) (Fin.cons a b)=
 ∑e:(Fin n↪Fin N),∑i:{i:Fin N//i∉Set.range e},rowMono a i.val*(∏j:Fin n,rowMono (b j) (e j)):=by
 classical
 unfold injMoment
 let F:(Σe:(Fin n↪Fin N),{i:Fin N//i∉Set.range e})→Poly N :=
   fun z=>rowMono a z.2.val*(∏j:Fin n,rowMono (b j) (z.1 j))
 have H:=Fintype.sum_sigma F
 rw [←H]
 apply Fintype.sum_equiv (extendEquiv N n)
 intro e
 rw [Fin.prod_univ_succ]
 rfl

lemma color_split{N n:ℕ}(e:Fin n↪Fin N)(f:Fin N→Poly N):
 ∑i:Fin N,f i=(∑i:{i:Fin N//i∉Set.range e},f i.val)+∑j:Fin n,f (e j):=by
 classical
 have H:=Fintype.sum_subtype_add_sum_subtype (fun i:Fin N=>i∉Set.range e) f
 rw [←H]
 congr 1
 let E:{i:Fin N//¬i∉Set.range e}≃Set.range e :=
  Equiv.subtypeEquivRight (fun _=>not_not)
 apply Fintype.sum_equiv (E.trans (Equiv.ofInjective e e.injective).symm)
 intro i
 change f i.val=f (e ((Equiv.ofInjective e e.injective).symm (E i)))
 exact congrArg f (congrArg Subtype.val ((Equiv.ofInjective e e.injective).apply_symm_apply (E i))).symm

lemma merge_weight{N n:ℕ}(e:Fin n↪Fin N)(a:Grade)(b:Fin n→Grade)(j:Fin n):
 rowMono a (e j)*(∏k:Fin n,rowMono (b k) (e k))=
 ∏k:Fin n,rowMono (Function.update b j (a+b j) k) (e k):=by
 classical
 rw [Fintype.prod_eq_mul_prod_compl j (fun k=>rowMono (b k) (e k))]
 conv_rhs=>rw [Fintype.prod_eq_mul_prod_compl j]
 rw [Function.update_self,←mul_assoc,rowMono_mul]
 apply congrArg (fun z:Poly N=>rowMono (a+b j) (e j)*z)
 apply Finset.prod_congr rfl
 intro k hk
 rw [Function.update_of_ne (by simpa using hk)]

theorem trace_times_distinct(N n:ℕ)(a:Grade)(b:Fin n→Grade):
 moment N a*injMoment N n b=
 injMoment N (n+1) (Fin.cons a b)+
 ∑j:Fin n,injMoment N n (Function.update b j (a+b j)):=by
 classical
 rw [injMoment_extend]
 unfold moment injMoment
 rw [Finset.mul_sum]
 simp_rw [Finset.sum_mul]
 calc
  _ = ∑e:(Fin n↪Fin N),((∑i:{i:Fin N//i∉Set.range e},rowMono a i.val*(∏j:Fin n,rowMono (b j) (e j)))+
     ∑j:Fin n,rowMono a (e j)*(∏k:Fin n,rowMono (b k) (e k))):=by
   apply Finset.sum_congr rfl
   intro e he
   exact color_split e _
  _ = _ := by
   rw [Finset.sum_add_distrib]
   apply congrArg (fun z:Poly N=>(∑e:(Fin n↪Fin N),∑i:{i:Fin N//i∉Set.range e},rowMono a i.val*(∏j:Fin n,rowMono (b j) (e j)))+z)
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro j hj
   apply Finset.sum_congr rfl
   intro e he
   exact merge_weight e a b j

#print axioms trace_times_distinct
end AdS5CFT4.SUSY.MultiSym
