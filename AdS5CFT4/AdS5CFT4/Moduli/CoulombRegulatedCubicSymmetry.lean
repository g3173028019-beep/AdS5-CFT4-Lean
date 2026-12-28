import AdS5CFT4.Moduli.CoulombRegulatedEvenCharge
/-! Ordered triple trace of three actual chiral bivectors has vanishing
symmetric part. An unused gamma makes the charge intertwiner even, so
this is a statement about the actual positive Weyl 16, not the full
Dirac representation. Six gamma slots always leave unused axes. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin
namespace AdS5CFT4.Moduli.RegulatedW
lemma spare_six(i j k l m n:I10):∃ b:I10,b≠i∧b≠j∧b≠k∧b≠l∧b≠m∧b≠n:=by
 classical
 by_contra hn
 have H:(Finset.univ:Finset I10)⊆{i,j,k,l,m,n}:=by
  intro b _
  by_contra hb
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hb
  exact hn ⟨b,hb⟩
 have A:=Finset.card_le_card H
 have B:=Finset.card_insert_le i ({j,k,l,m,n}:Finset I10)
 have C:=Finset.card_insert_le j ({k,l,m,n}:Finset I10)
 have D:=Finset.card_insert_le k ({l,m,n}:Finset I10)
 have E:=Finset.card_insert_le l ({m,n}:Finset I10)
 have F:=Finset.card_insert_le m ({n}:Finset I10)
 simp at A F
 omega
lemma trace_reverse_with_intertwiner {σ:Type*}[Fintype σ][DecidableEq σ]
 (A B C Q R:Matrix σ σ ℂ)(hQR:Q*R=1)(hRQ:R*Q=1)
 (ha:Aᵀ*Q= -(Q*A))(hb:Bᵀ*Q= -(Q*B))(hc:Cᵀ*Q= -(Q*C)):
 (A*B*C).trace+(A*C*B).trace=0:=by
 have H:(A*B*C)ᵀ*Q= -(Q*(C*B*A)):=by
  rw [Matrix.transpose_mul,Matrix.transpose_mul]
  calc
   _=Cᵀ*(Bᵀ*(Aᵀ*Q)):=by noncomm_ring
   _=Cᵀ*(Bᵀ*(-(Q*A))):=by rw [ha]
   _= -(Cᵀ*(Bᵀ*Q)*A):=by noncomm_ring
   _= -(Cᵀ*(-(Q*B))*A):=by rw [hb]
   _=(Cᵀ*Q)*B*A:=by noncomm_ring
   _= -(Q*C)*B*A:=by rw [hc]
   _=_:=by noncomm_ring
 have Htrace:(A*B*C).trace= -(C*B*A).trace:=by
  calc
   _=((A*B*C)ᵀ).trace:=(Matrix.trace_transpose _).symm
   _=(((A*B*C)ᵀ*Q)*R).trace:=by rw [mul_assoc ((A*B*C)ᵀ) Q R,hQR,mul_one]
   _=(-(Q*(C*B*A))*R).trace:=by rw [H]
   _= -((Q*(C*B*A)*R).trace):=by rw [neg_mul,Matrix.trace_neg]
   _= -((R*Q*(C*B*A)).trace):=by rw [Matrix.trace_mul_cycle]
   _=_:=by rw [hRQ,one_mul]
 rw [Matrix.trace_mul_cycle C B A] at Htrace
 rw [Htrace,neg_add_cancel]
theorem actual_chiral_three_antisymmetric(i j k l m n:I10)
 (ij:i≠j)(kl:k≠l)(mn:m≠n):
 (plusPair i j*plusPair k l*plusPair m n).trace+
 (plusPair i j*plusPair m n*plusPair k l).trace=0:=by
 obtain ⟨b,bi,bj,bk,bl,bm,bn⟩:=spare_six i j k l m n
 exact trace_reverse_with_intertwiner _ _ _
  (chargeEven b).toBlocks₁₁ (chargeEvenInv b).toBlocks₁₁
  (top_charge_even_right b) (top_charge_even_left b)
  (chiral_charge_intertwine b i j ij bi bj)
  (chiral_charge_intertwine b k l kl bk bl)
  (chiral_charge_intertwine b m n mn bm bn)
#print axioms actual_chiral_three_antisymmetric
end AdS5CFT4.Moduli.RegulatedW
