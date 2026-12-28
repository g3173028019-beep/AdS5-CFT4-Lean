import AdS5CFT4.Localization.OneBoxWeakBounds
import AdS5CFT4.Localization.MassPairs
/-! # Exact all-rank zero-rescaling derivative
The second derivative is a sum of genuine measured radial and center
moments, not the moment of independent Cartan eigenvalues. -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.OneBox

theorem product_zero{N:ℕ}(a:cartan N)(u:ℝ)(T:Finset (Fin N)):
    product a u T 0=profile u^T.card:=by simp [product,g]

theorem g1_zero(a u:ℝ):g1 a u 0= -a*profile1 u:=by simp [g1]
theorem g2_zero(a u:ℝ):g2 a u 0=a^2*profile2 u:=by simp [g2]

theorem product1_zero{N:ℕ}(a:cartan N)(u:ℝ)(T:Finset (Fin N)):
    product1 a u T 0= -(∑i∈T,a i)*profile1 u*profile u^(T.card-1):=by
  unfold product1
  simp_rw [product_zero,g1_zero]
  calc
    _=∑i∈T, -a i*profile1 u*profile u^(T.card-1):=by
      apply sum_congr rfl
      intro i I
      rw [card_erase_of_mem I]
      ring
    _=_:=by rw [←sum_mul,←sum_mul,sum_neg_distrib]

theorem square_sum{N:ℕ}(a:cartan N):
    (∑i:Fin N,(∑j∈univ.erase i,a j)*a i)=(MassPairs.traceX a)^2-∑i:Fin N,(a i)^2:=by
  unfold MassPairs.traceX
  have H(i:Fin N):(∑j∈univ.erase i,a j)=∑j:Fin N,a j-a i:=by
    have E:=sum_erase_add univ a (mem_univ i)
    linarith
  simp_rw [H,sub_mul]
  rw [sum_sub_distrib,←mul_sum,pow_two]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem weak2_zero{N:ℕ}(N2:2≤N)(a:cartan N)(u:ℝ):
    weak2 0 (a,u)= -((profile u^(N-2)*profile1 u^2)*
        ((MassPairs.traceX a)^2-∑i:Fin N,(a i)^2)+
      (profile u^(N-1)*profile2 u)*(∑i:Fin N,(a i)^2)):=by
  unfold weak2 product2
  simp_rw [product1_zero,product_zero,g1_zero,g2_zero]
  rw [neg_inj]
  calc
    _=∑i:Fin N,((profile u^(N-2)*profile1 u^2)*((∑j∈univ.erase i,a j)*a i)+
        (profile u^(N-1)*profile2 u)*(a i)^2):=by
      apply sum_congr rfl
      intro i _
      rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,show N-1-1=N-2 by omega]
      ring
    _=_:=by rw [sum_add_distrib,←mul_sum,←mul_sum,square_sum]

#print axioms weak2_zero
end AdS5CFT4.Localization.OneBox
