import AdS5CFT4.Perturbative.TwistorSixGale
import AdS5CFT4.Perturbative.TwistorLagrangeWedge
/-! # Six-term identity of actual momentum-twistor R-invariants.
On a regular nonzero four-column pivot and a nonzero affine Gale
coordinate patch, connect the true signed deleted-column cofactors
to the already proved degree-four exterior Lagrange cancellation.
This is the exact six-term identity, not an all-NMHV S-matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Finset
def gp (z:Six) (b:ℂ) (i:Fin 6):ℂ:=gale z 4 i+b*gale z 5 i
def gq (z:Six) (i:Fin 6):ℂ:=gale z 5 i/gale z 4 5
def gt (z:Six) (b:ℂ) (i:Fin 6):ℂ:=gq z i/gp z b i
theorem gale_factored (z:Six) (b:ℂ) (P:(pivot z).det≠0)
    (S:∀i,gp z b i≠0) (i j:Fin 6):
    gale z i j=gp z b i*gp z b j*(gt z b j-gt z b i):=by
  have C:gale z 4 5≠0:=by rw [gale_pivot];exact P
  have H:gale z i j=gp z b i*gq z j-gq z i*gp z b j:=by
    rw [actual_gale_decomposition z P i j]
    unfold gp gq
    field_simp [C]
    ring
  rw [H]
  unfold gt
  field_simp [S i,S j]
theorem gt_injective (z:Six) (b:ℂ) (P:(pivot z).det≠0) (S:∀i,gp z b i≠0)
    (R:∀i j,i≠j→gale z i j≠0):Function.Injective (gt z b):=by
  intro i j H
  by_contra N
  apply R i j N
  rw [gale_factored z b P S i j,H,sub_self,mul_zero]
theorem gp_total_nz (z:Six) (b:ℂ) (S:∀i,gp z b i≠0):
    (∏i:Fin 6,gp z b i)≠0:=prod_ne_zero_iff.mpr fun i _=>S i
def rowDenom (z:Six) (i:Fin 6):ℂ:=∏j∈univ.erase i,gale z i j
theorem erase_product (f:Fin 6→ℂ) (i:Fin 6):
    (∏j∈univ.erase i,f j)=∏j:Fin 5,f (i.succAbove j):=by
  have E:((univ:Finset (Fin 6)).erase i)=univ.map i.succAboveEmb:=by
    rw [Fin.univ_succAbove 5 i]
    simp
  rw [E,prod_map]
  rfl
theorem rowDenom_factored (z:Six) (b:ℂ) (P:(pivot z).det≠0) (S:∀i,gp z b i≠0) (i:Fin 6):
    rowDenom z i= -(gp z b i)^4*(∏j:Fin 6,gp z b j)*vandWeight (gt z b) i:=by
  have K:(univ.erase i:Finset (Fin 6)).card=5:=by simp
  have E:(∏j∈univ.erase i,(gt z b j-gt z b i))= -vandWeight (gt z b) i:=by
    unfold vandWeight
    calc
      _=∏j∈univ.erase i,(-1:ℂ)*(gt z b i-gt z b j):=by
        apply prod_congr rfl
        intro j _
        ring
      _=_:=by rw [prod_mul_distrib,prod_const,K];norm_num
  unfold rowDenom
  simp only [gale_factored z b P S i,prod_mul_distrib,prod_const,K,E]
  have H:gp z b i*(∏j∈univ.erase i,gp z b j)=∏j:Fin 6,gp z b j:=mul_prod_erase _ _ (mem_univ i)
  rw [←H]
  ring
section Odd
variable {V:Type*}[AddCommGroup V][Module ℂ V]
def rowQ (z:Six) (χ:Fin 6→Fin 4→V) (i:Fin 6) (a:Fin 4):V:=∑j:Fin 6,gale z i j•χ j a
def rowBracket (z:Six) (χ:Fin 6→Fin 4→V) (i:Fin 6):ExteriorAlgebra ℂ V:=
  (rowDenom z i)⁻¹•ExteriorAlgebra.ιMulti ℂ 4 (rowQ z χ i)
def galeA (z:Six) (b:ℂ) (χ:Fin 6→Fin 4→V) (a:Fin 4):V:=∑j:Fin 6,gp z b j•χ j a
def galeB (z:Six) (b:ℂ) (χ:Fin 6→Fin 4→V) (a:Fin 4):V:=∑j:Fin 6,(gp z b j*gt z b j)•χ j a
theorem rowQ_factored (z:Six) (b:ℂ) (P:(pivot z).det≠0) (S:∀i,gp z b i≠0)
    (χ:Fin 6→Fin 4→V) (i:Fin 6) (a:Fin 4):
    rowQ z χ i a=gp z b i•(gt z b i•(-galeA z b χ a)+galeB z b χ a):=by
  unfold rowQ galeA galeB
  simp only [smul_neg,←sum_neg_distrib,smul_sum,smul_add,smul_smul,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [gale_factored z b P S i j,show gp z b i*gp z b j*(gt z b j-gt z b i)=
      -(gp z b i*(gt z b i*gp z b j))+gp z b i*(gp z b j*gt z b j) by ring,add_smul,neg_smul]
theorem rowBracket_factored (z:Six) (b:ℂ) (P:(pivot z).det≠0) (S:∀i,gp z b i≠0)
    (R:∀i j,i≠j→gale z i j≠0) (χ:Fin 6→Fin 4→V) (i:Fin 6):
    rowBracket z χ i=
      (-(∏j:Fin 6,gp z b j))⁻¹•((vandWeight (gt z b) i)⁻¹•
        wedgePoly (gt z b i) (-galeA z b χ) (galeB z b χ)):=by
  have E:rowQ z χ i=(fun a=>gp z b i•(gt z b i•(-galeA z b χ a)+galeB z b χ a)):=
    funext (rowQ_factored z b P S χ i)
  have D: ExteriorAlgebra.ιMulti ℂ 4 (rowQ z χ i)=
      (gp z b i)^4•wedgePoly (gt z b i) (-galeA z b χ) (galeB z b χ):=by
    rw [E]
    unfold wedgePoly
    simpa only [prod_const,card_univ,Fintype.card_fin,Pi.neg_apply] using
      (ExteriorAlgebra.ιMulti ℂ 4 (M:=V)).map_smul_univ (fun _=>gp z b i)
        (fun a=>gt z b i•(-galeA z b χ a)+galeB z b χ a)
  have W:vandWeight (gt z b) i≠0:=by
    unfold vandWeight
    apply prod_ne_zero_iff.mpr
    intro j J
    exact sub_ne_zero.mpr (fun H=>(mem_erase.mp J).1 ((gt_injective z b P S R H).symm))
  unfold rowBracket
  rw [rowDenom_factored z b P S i,D,smul_smul,smul_smul]
  have E': (-(gp z b i)^4 * (∏j:Fin 6,gp z b j)*vandWeight (gt z b) i)⁻¹*(gp z b i)^4=
      (-(∏j:Fin 6,gp z b j))⁻¹*(vandWeight (gt z b) i)⁻¹:=by
    field_simp [S i,gp_total_nz z b S,W]
  rw [E']
theorem actual_gale_sum_zero (z:Six) (b:ℂ) (P:(pivot z).det≠0) (S:∀i,gp z b i≠0)
    (R:∀i j,i≠j→gale z i j≠0) (χ:Fin 6→Fin 4→V):∑i:Fin 6,rowBracket z χ i=0:=by
  simp only [rowBracket_factored z b P S R χ,←smul_sum,
    actual_wedge_lagrange _ (gt_injective z b P S R),smul_zero]
def deletedOdds (χ:Fin 6→Fin 4→V) (i:Fin 6):Fin 5→Fin 4→V:=fun j=>χ (i.succAbove j)
theorem rowQ_deleted (z:Six) (χ:Fin 6→Fin 4→V) (i:Fin 6) (a:Fin 4):
    rowQ z χ i a=(-1:ℂ)^i.val•fiveQ (deleted z i) (deletedOdds χ i) a:=by
  unfold rowQ fiveQ deletedOdds
  rw [Fin.sum_univ_succAbove _ i,gale_diag,zero_smul,zero_add,smul_sum]
  simp only [gale_deleted,smul_smul]
theorem rowBracket_deleted (z:Six) (χ:Fin 6→Fin 4→V) (i:Fin 6):
    rowBracket z χ i=(-1:ℂ)^i.val•fiveBracket (deleted z i) (deletedOdds χ i):=by
  let s:=(-1:ℂ)^i.val
  have E: rowDenom z i=s^5*fiveDenom (deleted z i):=by
    unfold rowDenom fiveDenom
    rw [erase_product]
    simp only [gale_deleted,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,s]
  have Q:rowQ z χ i=(fun a=>s•fiveQ (deleted z i) (deletedOdds χ i) a):=funext (rowQ_deleted z χ i)
  have F:ExteriorAlgebra.ιMulti ℂ 4 (rowQ z χ i)=s^4•fiveDelta (deleted z i) (deletedOdds χ i):=by
    rw [Q]
    unfold fiveDelta
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (ExteriorAlgebra.ιMulti ℂ 4 (M:=V)).map_smul_univ (fun _=>s)
        (fiveQ (deleted z i) (deletedOdds χ i))
  unfold rowBracket fiveBracket
  rw [E,F,smul_smul,smul_smul]
  have S:s^2=1:=by fin_cases i <;> norm_num [s]
  have G:(s^5*fiveDenom (deleted z i))⁻¹*s^4=s*(fiveDenom (deleted z i))⁻¹:=by
    have H4:s^4=1:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,S,one_pow]
    have H5:s^5=s:=by rw [show (5:ℕ)=4+1 by decide,pow_succ,H4,one_mul]
    rw [H4,H5,mul_one,mul_inv]
    have I:s⁻¹=s:=by
      apply inv_eq_of_mul_eq_one_right
      simpa only [pow_two] using S
    rw [I]
  rw [G]
theorem actual_six_term_patch (z:Six) (b:ℂ) (P:(pivot z).det≠0) (S:∀i,gp z b i≠0)
    (R:∀i j,i≠j→gale z i j≠0) (χ:Fin 6→Fin 4→V):
    ∑i:Fin 6,(-1:ℂ)^i.val•fiveBracket (deleted z i) (deletedOdds χ i)=0:=by
  simpa only [rowBracket_deleted] using actual_gale_sum_zero z b P S R χ
end Odd
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.actual_six_term_patch
