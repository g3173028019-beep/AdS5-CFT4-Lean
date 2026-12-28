import AdS5CFT4.Protected.GlobalContactPrimaryLower
/-! Actual leading-twist primary coincidence amplitude. Every
un-normalized scalar raising factor cancels its inverse in
the primary coefficient, and the remaining finite binomial
sum vanishes exactly for every nonzero spin. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalContactSpin
open Finset Complex

theorem coincident_term(d l k:ℕ)(hd:0<d)(hk:k≤l)(v:Vec)(z:Ambient)(hz:z.1≠0):
 pc d k (l-k)*wave d k v z*wave d (l-k) v z=
 ((2:ℂ)^l*(bil v z.2.2)^l*(z.1^(2*d+l))⁻¹)*
 ((-1:ℂ)^k/((k.factorial:ℂ)*((l-k).factorial:ℂ))):=by
 have E:k+(l-k)=l:=Nat.add_sub_of_le hk
 have T:(d+k)+(d+(l-k))=2*d+l:=by omega
 have R:(2:ℂ)^k*2^(l-k)=2^l:=by rw [←pow_add,E]
 have S:(bil v z.2.2)^k*(bil v z.2.2)^(l-k)=(bil v z.2.2)^l:=by rw [←pow_add,E]
 have U:(z.1^(d+k))⁻¹*(z.1^(d+(l-k)))⁻¹=(z.1^(2*d+l))⁻¹:=by
   rw [←mul_inv,←pow_add,T]
 calc
   _ = ((2:ℂ)^k*2^(l-k))*((bil v z.2.2)^k*(bil v z.2.2)^(l-k))*
       ((z.1^(d+k))⁻¹*(z.1^(d+(l-k)))⁻¹)*
       ((-1:ℂ)^k/((k.factorial:ℂ)*((l-k).factorial:ℂ))):=by
     unfold pc wave
     field_simp [fact_pos k,fact_pos (l-k),rise_ne d k hd,rise_ne d (l-k) hd,hz] <;>ring
   _=_:=by rw [R,S,U]

theorem actual_coincident_zero(d l:ℕ)(hd:0<d)(hl:0<l)(v:Vec)(z:Ambient)(hz:z.1≠0):
 paired d l v z z=0:=by
 unfold paired
 calc
  _=∑k∈range (l+1),((2:ℂ)^l*(bil v z.2.2)^l*(z.1^(2*d+l))⁻¹)*
       ((-1:ℂ)^k/((k.factorial:ℂ)*((l-k).factorial:ℂ))):=by
     apply sum_congr rfl;intro k hk
     exact coincident_term d l k hd (by simpa using hk) v z hz
  _=0:=by rw [←mul_sum,alternating_sum l hl,mul_zero]

#print axioms actual_coincident_zero
end AdS5CFT4.Protected.GlobalContactSpin
