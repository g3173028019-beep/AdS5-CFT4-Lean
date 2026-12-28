import AdS5CFT4.SUSY.CompactMixedAdjoint
/-! Finite Cauchy bound directly in the actual positive radial
Gram, via the exact sum of squared pair differences. No norm
topology or artificial trace coordinate pairing is assumed. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def normG{N:ℕ}(v:Mix N):ℝ:=(gram v v).re
lemma normG_nonneg{N:ℕ}(v:Mix N):0≤normG v:=gram_nonneg v
lemma normG_pos{N:ℕ}(v:Mix N)(h:v≠0):0<normG v:=gram_positive v h
lemma normG_sub{N:ℕ}(u v:Mix N):
    normG (u-v)=normG u+normG v-(gram u v).re-(gram v u).re:=by
  unfold normG
  simp only [gram_sub_left,gram_sub_right,Complex.sub_re]
  ring
lemma normG_add{N:ℕ}(u v:Mix N):
    normG (u+v)=normG u+normG v+(gram u v).re+(gram v u).re:=by
  unfold normG
  simp only [gram_add_left,gram_add_right,Complex.add_re]
  ring

theorem normG_sub_bound{N:ℕ}(u v:Mix N):normG (u-v)≤2*(normG u+normG v):=by
  have P:=normG_nonneg (u+v)
  rw [normG_add] at P
  rw [normG_sub]
  linarith

theorem normG_sum_bound{N:ℕ}{I:Type*}[Fintype I](v:I→Mix N):
    normG (∑i:I,v i)≤(Fintype.card I:ℝ)*∑i:I,normG (v i):=by
  have E:(∑i:I,∑j:I,normG (v i-v j))=
      2*((Fintype.card I:ℝ)*(∑i:I,normG (v i))-normG (∑i:I,v i)):=by
    simp only [normG_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]
    have H:(∑i:I,∑j:I,(gram (v i) (v j)).re)=normG (∑i:I,v i):=by
      simp only [normG,gram_sum_left,gram_sum_right,Complex.re_sum]
      exact Finset.sum_comm
    have J:(∑i:I,∑j:I,(gram (v j) (v i)).re)=normG (∑i:I,v i):=by
      rw [Finset.sum_comm];exact H
    rw [H,J]
    ring
  have P:0≤∑i:I,∑j:I,normG (v i-v j):=Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>normG_nonneg _
  rw [E] at P
  linarith

#print axioms normG_sub_bound
#print axioms normG_sum_bound
end AdS5CFT4.SUSY.CompactMixed
