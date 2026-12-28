import AdS5CFT4.SUSY.FullMixedTransposeFock
import AdS5CFT4.SUSY.FullMixedVertex
/-! Color transpose of the true normal-ordered one-loop matrix
vertex, valid for arbitrary spin-density h at finite rank.
This is color-transpose symmetry, not a planar trace assumption. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Matrix Finset
open SL2Finite (Ix color d E br E_trans d_d br_trans)

lemma color_transpose {N : ℕ} (r s p q : Ix N) :
    color (d r) (d s) (d p) (d q) = color r s p q := by
  unfold color
  rw [d_d,d_d,←Matrix.trace_transpose (br (E r:SL2Finite.Mat N ℂ) (E (d p))*br (E s) (E (d q))),
    Matrix.transpose_mul,br_trans,br_trans,Matrix.trace_mul_comm]
  have hr : br (E (d r):SL2Finite.Mat N ℂ) (E p) = -br (E p) (E (d r)) := by
    unfold br; rw [neg_sub]
  have hs : br (E (d s):SL2Finite.Mat N ℂ) (E q) = -br (E q) (E (d s)) := by
    unfold br; rw [neg_sub]
  rw [hr,hs,neg_mul_neg]

lemma ct_scale {K N : ℕ} (p : Odd K N) : fscale (ct p)=fscale p := by
  rcases p with ⟨a,i,j⟩;rfl

theorem ct_create {K L N : ℕ} (p : MMode K L N) :
    colorTranspose*create p=create (p.1,p.2.2,p.2.1)*colorTranspose := by
  rcases p with ⟨a,i,j⟩
  cases a with
  | inl a => exact ct_BC (L:=L) (a,i,j)
  | inr a =>
    change colorTranspose*FC (a,i,j)=FC (a,j,i)*colorTranspose
    unfold FC
    simp only [mul_smul_comm,smul_mul_assoc,ct_FCraw,ct_read,ct_scale]
    rfl

theorem ct_remove {K L N : ℕ} (p : MMode K L N) :
    colorTranspose*remove p=remove (p.1,p.2.2,p.2.1)*colorTranspose := by
  rcases p with ⟨a,i,j⟩
  cases a with
  | inl a => exact ct_BA (L:=L) (a,i,j)
  | inr a =>
    change colorTranspose*FA (a,i,j)=FA (a,j,i)*colorTranspose
    unfold FA
    simp only [mul_smul_comm,smul_mul_assoc,ct_FAraw,ct_read,ct_scale]
    rfl

def packetCT {K L N : ℕ} : Packet K L N ≃ Packet K L N :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.prodComm _ _))

lemma ct_coefficient {K L N : ℕ} (h : LPair K L→LPair K L→ℂ) (u v : Packet K L N) :
    coefficient h (packetCT u) (packetCT v)=coefficient h u v := by
  unfold coefficient
  change _ * color (d u.2.1) (d u.2.2) (d v.2.1) (d v.2.2) = _
  rw [color_transpose]
  rfl

private lemma transfer_four {A : Type*} [Semigroup A]
    (T a b c d a₁ b₁ c₁ d₁ : A)
    (ha:T*a=a₁*T) (hb:T*b=b₁*T) (hc:T*c=c₁*T) (hd:T*d=d₁*T) :
    T*((a*b)*(c*d))=((a₁*b₁)*(c₁*d₁))*T := by
  calc
    _=(((T*a)*b)*c)*d:=by simp only [mul_assoc]
    _=(((a₁*T)*b)*c)*d:=by rw [ha]
    _=(a₁*(T*b)*c)*d:=by simp only [mul_assoc]
    _=(a₁*(b₁*T)*c)*d:=by rw [hb]
    _=((a₁*b₁)*(T*c))*d:=by simp only [mul_assoc]
    _=((a₁*b₁)*(c₁*T))*d:=by rw [hc]
    _=((a₁*b₁)*c₁)*(T*d):=by simp only [mul_assoc]
    _=_:=by rw [hd]; simp only [mul_assoc]

lemma ct_ordered {K L N : ℕ} (u v : Packet K L N) :
    colorTranspose * ordered u v = ordered (packetCT u) (packetCT v) * colorTranspose := by
  unfold ordered pairCreate pairRemove
  exact transfer_four _ _ _ _ _ _ _ _ _ (ct_create (first u)) (ct_create (second u))
    (ct_remove (second v)) (ct_remove (first v))

private theorem sum_covariant {A I : Type*} [Ring A] [Algebra ℂ A] [Fintype I]
    (T : A) (e : I≃I) (c : I→I→ℂ) (O : I→I→A)
    (hc : ∀ u v,c (e u) (e v)=c u v)
    (ho : ∀ u v,T*O u v=O (e u) (e v)*T) :
    T*(∑ u,∑ v,c u v • O u v)=(∑ u,∑ v,c u v • O u v)*T := by
  simp only [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,ho]
  calc
    _ = ∑ u,∑ v,c (e u) (e v) • (O (e u) (e v)*T) := by simp only [hc]
    _ = ∑ u,∑ v,c (e u) v • (O (e u) v*T) := by
      apply sum_congr rfl
      intro u _
      exact Equiv.sum_comp e (fun v=>c (e u) v • (O (e u) v*T))
    _ = _ := Equiv.sum_comp e (fun u=>∑ v,c u v • (O u v*T))

theorem actual_transpose_H {K L N : ℕ} (h : LPair K L→LPair K L→ℂ) :
    colorTranspose*H (N:=N) h=H h*colorTranspose :=
  sum_covariant _ packetCT (coefficient h) ordered (ct_coefficient h) ct_ordered

#print axioms actual_transpose_H
end AdS5CFT4.SUSY.FullMixed
