import AdS5CFT4.Protected.GiantFermionClifford
import AdS5CFT4.SUSY.SchurIIBKillingRR

/-! A selected genuine Pauli-spinor embedding in the positive
ten-dimensional Weyl representation, for each normal spin branch.
It is explicitly constructed from the original two tensor factors,
rather than assuming that the D3 equation has the desired spectrum. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFermion
open Matrix
open AdS5CFT4.SUSY.IIBSpin
open AdS5CFT4.SUSY.SchurKK

abbrev W2:=Fin 2→ℂ
def sgn(b:Bool):ℂ:=if b then 1 else -1
def sEmbed(b:Bool)(w:W2):V4:=Sum.elim w ((-sgn b*Complex.I) • w)
def aSeed(b:Bool):V4:=if b then Sum.elim ![1,0] 0 else Sum.elim 0 ![1,0]
def embed(b:Bool)(w:W2):V32:=left (tens (sEmbed b w) (aSeed b))
def alpha(i:Fin 3):M32:= -T*S (Fin.castLE (by decide:3≤5) i)

lemma embed_chiral(b:Bool)(w:W2):chirality *ᵥ embed b w=embed b w:=evenLeft _ _
lemma embed_smul(b:Bool)(z:ℂ)(w:W2):embed b (z•w)=z•embed b w:=by
 ext p;rcases p with ⟨i,j⟩|p
 · cases i <;>simp [embed,sEmbed,tens,left,mul_assoc,mul_left_comm]
 · simp [embed,left]
lemma embed_add(b:Bool)(u w:W2):embed b (u+w)=embed b u+embed b w:=by
 ext p;rcases p with ⟨i,j⟩|p
 · cases i <;>simp [embed,sEmbed,tens,left,add_mul,mul_add]
 · simp [embed,left]
lemma embed_injective(b:Bool):Function.Injective (embed b):=by
 intro u w h
 ext j
 cases b
 · have H:=congrFun h (Sum.inl (Sum.inl j,Sum.inr (0:Fin 2)))
   simpa [embed,sEmbed,tens,left,aSeed] using H
 · have H:=congrFun h (Sum.inl (Sum.inl j,Sum.inl (0:Fin 2)))
   simpa [embed,sEmbed,tens,left,aSeed] using H

lemma measured_ads_spin(b:Bool):ga 0 *ᵥ aSeed b=(-Complex.I*sgn b) • aSeed b:=by
 cases b <;>ext p <;>rcases p with p|p <;>fin_cases p <;>
  norm_num [ga,scaleA,Γ,radial,aSeed,sgn,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply]

lemma tau_pauli_block(i:Fin 3):
 τ (Fin.castLE (by decide:3≤5) i)=Complex.I • Matrix.fromBlocks 0 (sig i) (-sig i) 0:=by
 have H:(Fin.castLE (by decide:3≤5) i)=((Fin.castLE (by decide:3≤4) i):Fin 4).castSucc:=rfl
 rw [H,τ_cast]
 have J:Γ ((Fin.castLE (by decide:3≤4) i):Fin 4).succ=off i:=by fin_cases i <;>rfl
 rw [J]
 simp [Γ,radial,off,Matrix.fromBlocks_multiply]

lemma tau_normal_block:
 τ 3*τ 4=Matrix.fromBlocks 0 (1:AdS5CFT4.SUSY.Bispinor) (-1) 0:=by
 rw [show (3:Fin 5)=(3:Fin 4).castSucc from rfl,τ_cast,show (4:Fin 5)=Fin.last 4 from rfl,τ_last]
 change (Complex.I • (radial*fourth))*(-radial)=_
 simp [radial,fourth,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
 ext a b;rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>norm_num [Matrix.smul_apply,Matrix.one_apply,Complex.I_mul_I]

lemma measured_sphere_pauli(i:Fin 3)(b:Bool)(w:W2):
 τ (Fin.castLE (by decide:3≤5) i) *ᵥ sEmbed b w=sgn b • sEmbed b (sig i *ᵥ w):=by
 rw [tau_pauli_block]
 cases b <;>fin_cases i <;>ext p <;>rcases p with p|p <;>fin_cases p <;>
  norm_num [sig,AdS5CFT4.SUSY.pauli,sEmbed,sgn,Matrix.mulVec,dotProduct,
   Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I] <;>
  ring_nf <;>try simp [Complex.I_sq] <;>ring

lemma measured_sphere_normal(b:Bool)(w:W2):
 (τ 3*τ 4) *ᵥ sEmbed b w=(-Complex.I*sgn b) • sEmbed b w:=by
 rw [tau_normal_block]
 cases b <;>ext p <;>rcases p with p|p <;>fin_cases p <;>
  norm_num [sEmbed,sgn,Matrix.mulVec,dotProduct,
   Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I] <;>
  ring_nf <;>try simp [Complex.I_sq] <;>ring

theorem original_alpha_action(i:Fin 3)(b:Bool)(w:W2):alpha i *ᵥ embed b w=embed b (sig i *ᵥ w):=by
 unfold alpha T S embed
 rw [Matrix.neg_mul,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,GS,oddS_left,Matrix.mulVec_smul,GA,oddA_right,
 measured_sphere_pauli,measured_ads_spin,tens_smul_left,tens_smul_right,left_smul,left_smul]
 cases b <;>simp [sgn,smul_smul,Complex.I_mul_I]

theorem original_normal_action(b:Bool)(w:W2):normalB *ᵥ embed b w=(-Complex.I*sgn b) • embed b w:=by
 unfold normalB S embed
 rw [←Matrix.mulVec_mulVec]
 simp only [GS]
 rw [oddS_left,Matrix.mulVec_smul,oddS_right,smul_smul,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul,Matrix.mulVec_mulVec,measured_sphere_normal,tens_smul_left,left_smul]

#print axioms embed_injective
#print axioms measured_sphere_pauli
#print axioms original_alpha_action
#print axioms original_normal_action
end AdS5CFT4.Protected.GiantFermion
