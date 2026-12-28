import AdS5CFT4.Perturbative.FermionBridgeDeterminant
import Mathlib.Data.Finset.Sort

/-! The unordered normalized sum equals the original ordered Wick
sum, not merely a plausible combinatorial factor. Every injection
of N fermions into a finite bridge has a unique sorted site set
and a permutation. Noninjections have zero Slater amplitude.
Reordering both actual determinants cancels their fermionic signs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionBridge
open Finset Matrix Equiv Equiv.Perm Function

abbrev SiteSet(n l:ℕ):= {s:Finset (Fin l) // s.card=n}
abbrev Occupation(n l:ℕ):= {f:Fin n→Fin l // Injective f}

def sorted{n l:ℕ}(s:SiteSet n l):Fin n↪o Fin l:=s.val.orderEmbOfFin s.property

def tagged{n l:ℕ}(t:SiteSet n l × Perm (Fin n)):Occupation n l:=
  ⟨fun i=>sorted t.1 (t.2 i),(sorted t.1).injective.comp t.2.injective⟩

theorem image_tagged{n l:ℕ}(s:SiteSet n l)(σ:Perm (Fin n)):
    univ.image ((tagged (s,σ)).val)=s.val:=by
  change univ.image ((sorted s) ∘ σ)=s.val
  rw [←image_image,show univ.image σ=univ by ext j;simp [σ.surjective]]
  exact image_orderEmbOfFin_univ s.val s.property

theorem tag_injective(n l:ℕ):Injective (@tagged n l):=by
  intro a b H
  obtain ⟨s,σ⟩:=a
  obtain ⟨t,τ⟩:=b
  have P:s.val=t.val:=by rw [←image_tagged s σ,←image_tagged t τ,H]
  have Q:s=t:=Subtype.ext P
  subst t
  have F:σ=τ:=by
    apply Equiv.ext
    intro i
    exact (sorted s).injective (congrFun (congrArg Subtype.val H) i)
  subst τ
  rfl

theorem tag_surjective(n l:ℕ):Surjective (@tagged n l):=by
  intro f
  let s:SiteSet n l:=⟨univ.image f.val,by rw [card_image_of_injective _ f.property];simp⟩
  let g:Fin n→s.val:=fun i=>⟨f.val i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have I:Injective g:=fun i j H=>f.property (congrArg Subtype.val H)
  have S:Surjective g:=by
    intro j
    obtain ⟨i,_,E⟩:=mem_image.mp j.property
    exact ⟨i,Subtype.ext E⟩
  let e:Fin n≃s.val:=Equiv.ofBijective g ⟨I,S⟩
  let σ:Perm (Fin n):=e.trans (s.val.orderIsoOfFin s.property).symm.toEquiv
  refine ⟨(s,σ),Subtype.ext ?_⟩
  funext i
  change sorted s (σ i)=f.val i
  unfold sorted σ
  rw [←coe_orderIsoOfFin_apply]
  simp [e,g]
  rfl

def occupancyEquiv(n l:ℕ):SiteSet n l × Perm (Fin n)≃Occupation n l:=
  Equiv.ofBijective tagged ⟨tag_injective n l,tag_surjective n l⟩

theorem perm_sign_squared{I:Type*}[Fintype I][DecidableEq I](σ:Perm I):
    signedCoeff σ*signedCoeff σ=1:=by
  obtain E|E:=Int.units_eq_one_or (sign σ) <;> simp [signedCoeff,E]

theorem readB_permuted{I B:Type*}[Fintype I][DecidableEq I]
    (D:Matrix B I ℂ)(f:I→B)(σ:Perm I):
    det (readB D (f∘σ))=signedCoeff σ*det (readB D f):=by
  simpa [readB,signedCoeff,Units.smul_def] using det_permute σ (readB D f)

theorem product_invariant{n l:ℕ}(A:Matrix (Fin n) (Fin l) ℂ)
    (D:Matrix (Fin l) (Fin n) ℂ)(s:SiteSet n l)(σ:Perm (Fin n)):
    det (readA A ((tagged (s,σ)).val))*det (readB D ((tagged (s,σ)).val))=
      det (readA A (sorted s))*det (readB D (sorted s)):=by
  change det (readA A ((sorted s)∘σ))*det (readB D ((sorted s)∘σ))=_
  rw [column_permute,readB_permuted]
  calc
    _=(signedCoeff σ*signedCoeff σ)*(det (readA A (sorted s))*det (readB D (sorted s))):=by ring
    _=_:=by rw [perm_sign_squared,one_mul]

def orderedOverlap{n l:ℕ}(A:Matrix (Fin n) (Fin l) ℂ)(D:Matrix (Fin l) (Fin n) ℂ):ℂ:=
  ∑ s:SiteSet n l,det (readA A (sorted s))*det (readB D (sorted s))

theorem unordered_is_ordered{n l:ℕ}(A:Matrix (Fin n) (Fin l) ℂ)
    (D:Matrix (Fin l) (Fin n) ℂ):
    actualOverlap A D=orderedOverlap A D:=by
  classical
  unfold actualOverlap orderedOverlap
  simp only [Fintype.card_fin]
  apply (div_eq_iff (by positivity:(n.factorial:ℂ)≠0)).mpr
  calc
    _=∑ f:Occupation n l,det (readA A f.val)*det (readB D f.val):=by
      have S:(∑ f:Occupation n l,det (readA A f.val)*det (readB D f.val))=
          ∑ f∈univ.filter (fun f:Fin n→Fin l=>Injective f),det (readA A f)*det (readB D f):=by
        rw [←sum_subtype_eq_sum_filter,subtype_univ]
      rw [S]
      symm
      apply sum_subset (filter_subset _ _)
      intro f hf nf
      have N:¬ Injective f:=by simpa using nf
      obtain ⟨i,j,H,E⟩:∃ i j,f i=f j ∧ i≠j:=by
        unfold Injective at N
        push_neg at N
        exact N
      rw [repeated_bridge_zero A f i j E H,zero_mul]
    _=∑ t:SiteSet n l × Perm (Fin n),
        det (readA A ((tagged t).val))*det (readB D ((tagged t).val)):=by
      symm
      apply Fintype.sum_equiv (occupancyEquiv n l)
      intro t
      rfl
    _=∑ s:SiteSet n l,∑ σ:Perm (Fin n),
        det (readA A (sorted s))*det (readB D (sorted s)):=by
      rw [Fintype.sum_prod_type]
      simp_rw [product_invariant]
    _=_:=by simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul];rw [←mul_sum,mul_comm]

theorem actual_ordered_det{n l:ℕ}(A:Matrix (Fin n) (Fin l) ℂ)
    (D:Matrix (Fin l) (Fin n) ℂ):
    orderedOverlap A D=det (A*D):=by rw [←unordered_is_ordered,actual_overlap_det]

#print axioms actual_ordered_det
end AdS5CFT4.Perturbative.FermionBridge
