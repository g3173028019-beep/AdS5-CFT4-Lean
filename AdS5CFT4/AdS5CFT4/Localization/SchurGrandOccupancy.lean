import AdS5CFT4.Localization.SchurGasInfinite
/-! Actual combinatorial coefficient of the finite Schur gas
grand determinant, independently of the Jacobi product.
The existing measured gas sums over labelled injective
assignments. Dividing by n! is justified by the actual
bijection with an n-element occupied-mode subset and all its
n! orderings. -/
noncomputable section
open Finset
open scoped Classical
namespace AdS5CFT4.Localization.SchurGrand
open SchurGas

private def img{ι:Type*}(n:ℕ)(e:Fin n ↪ ι):Finset ι:=univ.map e
private lemma mem_img{ι:Type*}{n:ℕ}(e:Fin n ↪ ι)(x:ι):x∈img n e↔∃i,e i=x:=by
  simp [img]
private lemma img_card{ι:Type*}{n:ℕ}(e:Fin n ↪ ι):(img n e).card=n:=by simp [img]

private def fiberOrder{ι:Type*}{n:ℕ}(t:Finset ι):
    {e:Fin n ↪ ι // img n e=t} ≃ (Fin n ≃ t) where
  toFun e:=Equiv.ofBijective (fun i=>⟨e.val i,by have H: e.val i∈img n e.val:=(mem_img _ _).mpr ⟨i,rfl⟩;simpa only [e.property] using H⟩)
    ⟨fun i j H=>e.val.injective (congrArg Subtype.val H),
      fun x=>by
        have W:x.val∈img n e.val:=by simpa only [e.property] using x.property
        obtain ⟨i,E⟩:=(mem_img _ _).mp W
        exact ⟨i,Subtype.ext E⟩⟩
  invFun h:=⟨h.toEmbedding.trans (Function.Embedding.subtype (·∈t)),by
    ext x;rw [mem_img];constructor
    · rintro ⟨i,rfl⟩;exact (h i).property
    · intro X;obtain ⟨i,E⟩:=h.surjective ⟨x,X⟩
      exact ⟨i,congrArg Subtype.val E⟩⟩
  left_inv e:=Subtype.ext (by ext i;rfl)
  right_inv h:=by ext i;rfl

private theorem image_weight{ι:Type*}{n:ℕ}(e:Fin n ↪ ι)(w:ι→ℝ):
    (∏i:Fin n,w (e i))=∏x∈img n e,w x:=by simp [img,prod_map]

theorem actual_embedding_sum{ι:Type*}[Fintype ι](n:ℕ)(w:ι→ℝ):
    (∑ e:Fin n ↪ ι,∏i,w (e i))/(n.factorial:ℝ)=
      ∑t:Finset ι,if t.card=n then ∏i∈t,w i else 0:=by
  have A:(n.factorial:ℝ)≠0:=by exact_mod_cast (Nat.factorial_ne_zero n)
  let E:=Equiv.sigmaFiberEquiv (img (ι:=ι) n)
  rw [←E.sum_comp,Fintype.sum_sigma,sum_div]
  apply sum_congr rfl;intro t _
  change (∑e:{e:Fin n ↪ ι // img n e=t},∏i,w (e.val i))/(n.factorial:ℝ)=_
  have V(e:{e:Fin n ↪ ι // img n e=t}):(∏i,w (e.val i))=∏i∈t,w i:=by
    rw [image_weight,e.property]
  simp_rw [V]
  by_cases T:t.card=n
  · have C:Fintype.card {e:Fin n ↪ ι // img n e=t}=n.factorial:=by
      let K:Fin n ≃ t:=Fintype.equivOfCardEq (by simp [T])
      rw [Fintype.card_congr (fiberOrder t),Fintype.card_equiv K,Fintype.card_fin]
    simp [T,Finset.sum_const,C,nsmul_eq_mul,A]
  · have I:IsEmpty {e:Fin n ↪ ι // img n e=t}:=⟨fun e=>T (e.property ▸ img_card e.val)⟩
    simp [T]

def finiteOccupation{ι:Type*}[Fintype ι](n:ℕ)(w:ι→ℝ):ℝ:=
    (∑a:Fin n→ι,if Function.Injective a then ∏i,w (a i) else 0)/(n.factorial:ℝ)
theorem selected_subsets{ι:Type*}[Fintype ι](n:ℕ)(w:ι→ℝ):
    finiteOccupation n w=∑t:Finset ι,if t.card=n then ∏i∈t,w i else 0:=by
  unfold finiteOccupation
  rw [←actual_embedding_sum]
  congr 1
  let E:{a:Fin n→ι // Function.Injective a}≃(Fin n ↪ ι):=
    ⟨fun a=>⟨a.val,a.property⟩,fun e=>⟨e,e.injective⟩,fun a=>rfl,fun e=>rfl⟩
  rw [←E.sum_comp]
  simp only [E,Equiv.coe_fn_mk]
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) (fun a:Fin n→ι=>∏i,w (a i))

theorem no_excess{ι:Type*}[Fintype ι](n:ℕ)(w:ι→ℝ)(N:Fintype.card ι<n):
    finiteOccupation n w=0:=by
  rw [selected_subsets]
  apply sum_eq_zero;intro t _
  have W:t.card≤Fintype.card ι:=card_le_univ t
  simp [show t.card≠n by omega]

theorem finite_grand_product{ι:Type*}[Fintype ι](w:ι→ℝ)(κ:ℝ):
    (∑'n:ℕ,finiteOccupation n w*κ^n)=∏i:ι,(1+κ*w i):=by
  rw [tsum_eq_sum (s:=range (Fintype.card ι+1)) (fun n H=>by
    have N:Fintype.card ι<n:=by simp at H;omega
    simp [no_excess n w N])]
  simp_rw [selected_subsets,sum_mul]
  rw [sum_comm]
  have E(t:Finset ι):(∑n∈range (Fintype.card ι+1),(if t.card=n then ∏i∈t,w i else 0)*κ^n)=
    (∏i∈t,w i)*κ^t.card:=by
    rw [sum_eq_single t.card]
    · simp
    · intro n _ H;simp [H.symm]
    · intro H;exact (H (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)))).elim
  simp_rw [E]
  rw [prod_one_add]
  have Z:∑t∈(univ:Finset ι).powerset,∏i∈t,κ*w i=∑t:Finset ι,∏i∈t,κ*w i:=by
    rw [powerset_univ]
  rw [Z]
  apply sum_congr rfl;intro t _
  rw [prod_mul_distrib,prod_const]
  ring

#print axioms actual_embedding_sum
#print axioms selected_subsets
#print axioms finite_grand_product
end AdS5CFT4.Localization.SchurGrand
