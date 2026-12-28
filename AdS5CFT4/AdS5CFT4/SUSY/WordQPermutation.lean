import AdS5CFT4.SUSY.WordQColor
/-! Genuine arbitrary-word slot relabeling and graded two-slot
interchange. The sign is an actual projector onto two odd
letters, not an assumed sign character. Adjacent chain
commutation is handled separately. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open scoped TensorProduct
open Matrix BigOperators Function

def plainWordPerm{n:ℕ}(π:Equiv.Perm (Fin n)):WOp n:=
 (PiTensorProduct.reindex ℂ (fun _:Fin n=>Fock) π).toLinearMap
lemma plainWordPerm_basis{n:ℕ}(π:Equiv.Perm (Fin n))(p:WordOcc n):
 plainWordPerm π (wordBasis n p)=wordBasis n (p ∘ π.symm):=by
 simp [plainWordPerm,wordBasis_read,PiTensorProduct.reindex_tprod,Function.comp_def]
lemma perm_map{n:ℕ}(π:Equiv.Perm (Fin n))(f:Fin n→Op):
 plainWordPerm π*PiTensorProduct.map f=PiTensorProduct.map (fun i=>f (π.symm i))*plainWordPerm π:=by
 exact (PiTensorProduct.map_comp_reindex_eq f π).symm
lemma perm_site{n:ℕ}(π:Equiv.Perm (Fin n))(j:Fin n)(A:Op):
 plainWordPerm π*site j A=site (π j) A*plainWordPerm π:=by
 unfold site
 rw [perm_map]
 have E:(fun i=>slotFamily j A (π.symm i))=slotFamily (π j) A:=by
  funext i
  by_cases H:i=π j
  · subst i;simp [siteFamily_here]
  · have K:π.symm i≠j:=by intro h;apply H;rw [←h,Equiv.apply_symm_apply]
    simp [siteFamily_else _ _ _ H,siteFamily_else _ _ _ K]
 rw [E]

lemma site_comp_same{n:ℕ}(j:Fin n)(A B:Op):
 site j A*site j B=site j (A*B):=by
 unfold site
 rw [←PiTensorProduct.map_mul]
 apply congrArg PiTensorProduct.map
 funext i
 by_cases H:i=j
 · subst i;simp [siteFamily_here]
 · simp [siteFamily_else _ _ _ H]
lemma site_comm_distinct{n:ℕ}(i j:Fin n)(h:i≠j)(A B:Op):
 site i A*site j B=site j B*site i A:=by
 unfold site
 rw [←PiTensorProduct.map_mul,←PiTensorProduct.map_mul]
 apply congrArg PiTensorProduct.map
 funext k
 by_cases H:k=i
 · subst k;simp [siteFamily_here,siteFamily_else _ _ _ h]
 · by_cases J:k=j
   · subst k;simp [siteFamily_here,siteFamily_else _ _ _ H]
   · simp [siteFamily_else _ _ _ H,siteFamily_else _ _ _ J]
lemma site_one{n:ℕ}(j:Fin n):site j 1=1:=by
 unfold site slotFamily
 rw [Function.update_eq_self]
 exact PiTensorProduct.map_one
lemma site_smul{n:ℕ}(j:Fin n)(c:ℂ)(A:Op):site j (c • A)=c • site j A:=
 PiTensorProduct.map_update_smul (fun _:Fin n=>(1:Op)) j c A
lemma site_sub{n:ℕ}(j:Fin n)(A B:Op):site j (A-B)=site j A-site j B:=by
 have H:A-B=A+(-1:ℂ) • B:=by
  apply LinearMap.ext;intro v
  change A v-B v=A v+(-1:ℂ) • B v
  module
 rw [H,site_add,site_smul]
 apply LinearMap.ext;intro v
 change site j A v+(-1:ℂ) • site j B v=site j A v-site j B v
 module
lemma site_sub_proj{n:ℕ}(j:Fin n):site j oddProj=(1/2:ℂ) • (1-site j parityOp):=by
 unfold oddProj;rw [site_smul,site_sub,site_one]
lemma oddProj_square:oddProj*oddProj=oddProj:=by
 apply basis.ext
 intro p
 obtain ⟨b,h⟩:=parityFlag p.2.card
 have H:=signed_eigen p b h
 rw [Module.End.mul_apply,oddProj_read b _ H]
 cases b <;>simp [oddProj_read _ _ H]
lemma oddProj_parity_comm:oddProj*parityOp=parityOp*oddProj:=by
 apply LinearMap.ext;intro v
 unfold oddProj
 simp [LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,map_smul,map_sub]
lemma oddProj_odd(A:Op)(h:parityOp*A= -(A*parityOp)):
 oddProj*A=A*(1-oddProj):=by
 apply LinearMap.ext;intro v
 have E:=LinearMap.congr_fun h v
 change parityOp (A v)= -(A (parityOp v)) at E
 unfold oddProj
 simp only [LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,Module.End.one_apply,map_sub,map_smul]
 rw [E]
 module

def signSwitch{n:ℕ}(p q:Fin n):WOp n:=1-2*(site p oddProj*site q oddProj)
def gradedWordSwap{n:ℕ}(p q:Fin n):WOp n:=plainWordPerm (Equiv.swap p q)*signSwitch p q

lemma oddProj_site_basis{n:ℕ}(j:Fin n)(p:WordOcc n)(b:Bool)
 (h:(-1:ℂ)^(p j).2.card=paritySign b):
 site j oddProj (wordBasis n p)=if b then wordBasis n p else 0:=by
 rw [wordBasis_read]
 unfold site
 rw [PiTensorProduct.map_tprod]
 have E:=oddProj_read b (basis (p j)) (signed_eigen _ b h)
 have H:(fun i=>slotFamily j oddProj i (basis (p i)))=
  Function.update (fun i=>basis (p i)) j (if b then basis (p j) else 0):=by
  funext i
  by_cases K:i=j
  · subst i;rw [siteFamily_here,Function.update_self,E]
  · simp [siteFamily_else _ _ _ K,Function.update_of_ne K]
 rw [H]
 cases b
 · simp
 · simp [Function.update_eq_self]
theorem gradedWordSwap_basis{n:ℕ}(p q:Fin n)(x:WordOcc n)(a b:Bool)
 (ha:(-1:ℂ)^(x p).2.card=paritySign a)(hb:(-1:ℂ)^(x q).2.card=paritySign b):
 gradedWordSwap p q (wordBasis n x)=swapSign a b • wordBasis n (x ∘ (Equiv.swap p q).symm):=by
 unfold gradedWordSwap signSwitch
 rw [two_mul]
 simp only [Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,map_sub,LinearMap.add_apply,map_add]
 rw [oddProj_site_basis q x b hb]
 cases b
 · simp [swapSign,plainWordPerm_basis]
 · simp only [ite_true]
   rw [oddProj_site_basis p x a ha,plainWordPerm_basis]
   cases a <;>simp [swapSign,plainWordPerm_basis] <;>module
#print axioms perm_site
#print axioms oddProj_odd
#print axioms gradedWordSwap_basis
end AdS5CFT4.SUSY.Singleton.IndexDifferential
