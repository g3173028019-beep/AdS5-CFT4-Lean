import AdS5CFT4.Localization.SurfacePairingActual
import AdS5CFT4.Localization.SurfaceCPOCycle
import AdS5CFT4.Localization.SurfaceWishartEuler
/-! General finite-Levi off-block trace as the actual Wick sum over
fixed-point-free involutions on the labeled cyclic trace. The row
consistency of each involution is exactly the orbit condition of
pγ⁻¹; block exclusions stay in the real color count. -/
noncomputable section
open Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.SurfacePairing
open AdS5CFT4.Protected Gaussian ColorLoops FlavorWick SurfaceCPO
open SurfaceWishart (rowPerm)

abbrev Pairing(q:ℕ):={p:Equiv.Perm (Fin q)//(∀i,p (p i)=i)∧(∀i,p i≠i)}
def edges{N q:ℕ}(u:Fin q→Fin N)(i:Fin q):Fin N×Fin N:=(u i,u (finRotate q i))
def permitted{N q:ℕ}{L:Type*}(b:Fin N→L)(u:Fin q→Fin N):Prop:=∀i,b (u i)≠b (u (finRotate q i))

lemma reversed_iff{N q:ℕ}(p:Equiv.Perm (Fin q))(H:∀i,p (p i)=i)(u:Fin q→Fin N):
    (∀i,edges u (p i)=(edges u i).swap)↔consistent (rowPerm q p) u:=by
  constructor
  · intro A i
    have E:=congrArg Prod.fst (A ((finRotate q).symm i))
    change u (p ((finRotate q).symm i))=u (finRotate q ((finRotate q).symm i)) at E
    rw [Equiv.apply_symm_apply] at E
    exact E
  · intro A i
    have E(j:Fin q):u (p j)=u (finRotate q j):=by
      have Q:=A (finRotate q j)
      change u (p ((finRotate q).symm (finRotate q j)))=u (finRotate q j) at Q
      rw [Equiv.symm_apply_apply] at Q;exact Q
    apply Prod.ext
    · exact E i
    · change u (finRotate q (p i))=u i
      rw [←E (p i),H]

def matchingColor{N q:ℕ}{L:Type*}(b:Fin N→L)(u:Fin q→Fin N)(U:permitted b u):
    Match (edges u)≃{p:Pairing q//consistent (rowPerm q p.val) u} where
  toFun p:=⟨⟨p.val,p.property.1,fun i H↦by
       have E:=congrArg Prod.fst (p.property.2 i)
       change u (p.val i)=u (finRotate q i) at E
       rw [H] at E
       exact U i (congrArg b E)⟩,
       (reversed_iff p.val p.property.1 u).mp p.property.2⟩
  invFun p:=⟨p.val.val,p.val.property.1,(reversed_iff p.val.val p.val.property.1 u).mpr p.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

def observed{N q:ℕ}{L:Type*}[DecidableEq L](b:Fin N→L)(σ:ℂ)(u:Fin q→Fin N)(z:SurfaceCPO.State (Fin N)):ℂ:=
  ∏i:Fin q,fluct b σ z (u i) (u (finRotate q i))
lemma observed_L1{N q:ℕ}{L:Type*}[DecidableEq L](b:Fin N→L)(σ:ℂ)(u:Fin q→Fin N):
    Integrable (observed b σ u) (ensemble (Fin N×Fin N)):=by
  have E:observed b σ u=fun z↦maskedWord b σ z (List.ofFn (edges u)):=by
    funext z;simp [observed,maskedWord,List.map_ofFn,List.prod_ofFn,edges,Function.comp_def]
  rw [E]
  exact masked_word_i b σ _
lemma observed_actual{N q:ℕ}{L:Type*}[DecidableEq L](b:Fin N→L)(σ:ℂ)(u:Fin q→Fin N):
    (∫z,observed b σ u z ∂ensemble (Fin N×Fin N))=
      σ^q*∑p:Pairing q,if permitted b u∧consistent (rowPerm q p.val) u then (1:ℂ) else 0:=by
  by_cases U:permitted b u
  · have E(z:SurfaceCPO.State (Fin N)):observed b σ u z=σ^q*∏i:Fin q,raw z (edges u i):=by
      unfold observed
      simp_rw [fluct,if_neg (U _),prod_mul_distrib]
      simp [edges]
    simp_rw [E,integral_const_mul]
    rw [actual_involutions _ (fun i↦by intro H;exact U i (congrArg b H))]
    rw [Fintype.card_congr (matchingColor b u U),Fintype.card_subtype]
    congr 1
    simp only [U,true_and]
    exact_mod_cast (Finset.sum_boole (R:=ℕ) (fun p:Pairing q↦consistent (rowPerm q p.val) u) univ).symm
  · have V:∃i,b (u i)=b (u (finRotate q i)):=by simpa [permitted] using U
    obtain ⟨i,I⟩:=V
    have E(z:SurfaceCPO.State (Fin N)):observed b σ u z=0:=by
      unfold observed;apply prod_eq_zero (mem_univ i);simp [fluct,I]
    simp [E,U]

def colorCount{N q:ℕ}{L:Type*}[DecidableEq L](b:Fin N→L)(p:Pairing q):ℕ:=
  ∑u:Fin q→Fin N,if permitted b u∧consistent (rowPerm q p.val) u then 1 else 0
def generalMoment{N q:ℕ}{L:Type*}[DecidableEq L](b:Fin N→L)(σ:ℂ):ℂ:=
  ∫z:SurfaceCPO.State (Fin N),Matrix.trace ((fluctMatrix b σ z)^q) ∂ensemble (Fin N×Fin N)
theorem actual_finite{N q:ℕ}{L:Type*}[DecidableEq L](Q:0<q)(b:Fin N→L)(σ:ℂ):
    generalMoment (q:=q) b σ=σ^q*∑p:Pairing q,(colorCount b p:ℂ):=by
  have E(z:SurfaceCPO.State (Fin N)):Matrix.trace ((fluctMatrix b σ z)^q)=∑u:Fin q→Fin N,observed b σ u z:=by
    have P:productMatrices (fun _:Fin q↦fluctMatrix b σ z)=(fluctMatrix b σ z)^q:=by simp [productMatrices,List.ofFn_const,List.prod_replicate]
    rw [←P,actual_cyclic_trace Q]
    rfl
  unfold generalMoment
  simp_rw [E]
  rw [integral_finsetSum _ (fun u _↦observed_L1 b σ u)]
  simp_rw [observed_actual,←mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl;intro p _
  unfold colorCount
  push_cast
  rfl
#print axioms matchingColor
#print axioms actual_finite
end AdS5CFT4.Localization.SurfacePairing
