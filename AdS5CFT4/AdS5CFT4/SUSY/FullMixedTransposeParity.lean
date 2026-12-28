import AdS5CFT4.SUSY.FullMixedTransposeVertex
import AdS5CFT4.SUSY.FullMixedCharge
/-! Actual finite-rank transpose preserves the gauge-singlet
sector and has genuinely square-one action. At fixed total
word length ℓ, charge conjugation A→−Aᵀ differs by (-1)^ℓ. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Matrix Finset

lemma ctOcc_sq {K N : ℕ} (t : Occ K N) : ctOcc (ctOcc t)=t := by
  ext q
  simp

lemma ctFer_sq {K N : ℕ} (v : F K N) : ctFer (ctFer v)=v := by
  have H : (ctVec (K:=K) (N:=N)).comp ctVec=LinearMap.id := by
    apply LinearMap.ext
    intro v
    funext p
    change v (ct (ct p))=v p
    rw [ct_sq]
  have E : (ctFer (K:=K) (N:=N)).comp ctFer=AlgHom.id ℂ (F K N) := by
    rw [ctFer,ExteriorAlgebra.map_comp_map,H,ExteriorAlgebra.map_id]
  exact congrArg (fun L : F K N→ₐ[ℂ] F K N=>L v) E

theorem ct_square (K L N : ℕ) :
    (colorTranspose : Op K L N)*colorTranspose=1 := by
  apply Finsupp.lhom_ext
  intro t v
  simp only [Module.End.mul_apply,ct_single,ctOcc_sq,ctFer_sq,Module.End.one_apply]

lemma ct_bilinear {K L N : ℕ} (p q : MMode K L N) :
    colorTranspose*(create p*remove q) =
      (create (p.1,p.2.2,p.2.1)*remove (q.1,q.2.2,q.2.1))*colorTranspose := by
  rw [←mul_assoc,ct_create,mul_assoc,ct_remove,←mul_assoc]

theorem ct_G {K L N : ℕ} (a b : Fin N) :
    (colorTranspose : Op K L N)*G a b= -(G b a*colorTranspose) := by
  apply LinearMap.ext
  intro w
  have B (p q : MMode K L N) :
      colorTranspose (create p (remove q w)) =
        create (p.1,p.2.2,p.2.1) (remove (q.1,q.2.2,q.2.1) (colorTranspose w)) :=
    congrArg (fun M : Op K L N=>M w) (ct_bilinear p q)
  simp only [G,Module.End.mul_apply,LinearMap.sum_apply,map_sum,LinearMap.sub_apply,map_sub,LinearMap.neg_apply,B]
  simp only [←sum_neg_distrib,neg_sub]

theorem actual_ct_singlet {K L N : ℕ} (v : Mix K L N)
    (h : ∀ a b : Fin N, G a b v=0) :
    ∀ a b : Fin N,G a b (colorTranspose v)=0 := by
  intro a b
  have E:=congrArg (fun M : Op K L N=>M v) (ct_G (K:=K) (L:=L) b a)
  change colorTranspose (G b a v)= -(G a b (colorTranspose v)) at E
  rw [h,map_zero] at E
  exact neg_eq_zero.mp E.symm

theorem ct_count {K L N : ℕ} (c : Label K L) :
    colorTranspose*countMode (N:=N) c=countMode c*colorTranspose := by
  unfold countMode
  simp only [mul_sum,sum_mul,ct_bilinear]
  exact Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N))
    (fun r => create (c,r)*remove (c,r)*colorTranspose)

theorem ct_length {K L N : ℕ} :
    colorTranspose*chargeOp (N:=N) (fun _ : Label K L=>(1:ℂ)) =
      chargeOp (fun _ : Label K L=>1)*colorTranspose := by
  unfold chargeOp
  simp only [one_smul,mul_sum,sum_mul,ct_count]

theorem H_length {K L N : ℕ} (h : LPair K L→LPair K L→ℂ) :
    chargeOp (N:=N) (fun _ : Label K L=>(1:ℂ))*H h =
      H h*chargeOp (fun _ : Label K L=>1) := by
  apply H_charge
  intro a b E
  exfalso
  exact E rfl

def chargeConj {K L N : ℕ} (ell : ℕ) : Op K L N := (-1:ℂ)^ell • colorTranspose

theorem chargeConj_H {K L N : ℕ} (ell : ℕ) (h : LPair K L→LPair K L→ℂ) :
    chargeConj ell*H (N:=N) h=H h*chargeConj ell := by
  unfold chargeConj
  rw [smul_mul_assoc,mul_smul_comm,actual_transpose_H]

theorem chargeConj_square {K L N : ℕ} (ell : ℕ) :
    (chargeConj (K:=K) (L:=L) (N:=N) ell)^2=1 := by
  unfold chargeConj
  rw [pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,ct_square,←pow_add,←two_mul,pow_mul]
  norm_num

#print axioms actual_ct_singlet
#print axioms ct_length
#print axioms H_length
#print axioms chargeConj_H
#print axioms chargeConj_square
end AdS5CFT4.SUSY.FullMixed
