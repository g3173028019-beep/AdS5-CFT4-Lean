import AdS5CFT4.Protected.GiantAllLightTransfer
noncomputable section
namespace AdS5CFT4.Protected.GiantAllCut
open Finset MvPolynomial Exterior
open AdS5CFT4.Protected.TraceSplit (P)
open AdS5CFT4.Perturbative.BargmannTransport (inner_add_right inner_conj)
open scoped Classical BigOperators ComplexConjugate
variable {α:Type*} [Fintype α] {N J q:ℕ}
/-- The monic SPO component of a column is fixed by Newton's coefficient; M is the actual measured orthogonal multitrace remainder. -/
theorem actual_SPO_transfer(w:α→List ℕ)(a:α→ℂ)(h:∀i,wordCharge (w i)=q)(hq:q≤N)(M:P N)
 (E:column N q=C ((-1:ℂ)^(q-1)/(q:ℂ))*lightPacket N w a+M)
 (O:Gaussian.inner (lightPacket N w a) M=0):
 Gaussian.inner (lightPacket N w a*column N J) (column N (J+q))=
 fNorm N (J+q)*(((-1:ℂ)^(q-1)/(q:ℂ))*Gaussian.inner (lightPacket N w a) (lightPacket N w a))/fNorm N q:=by
 apply (eq_div_iff (norm_nezero hq)).mpr
 rw [mul_comm _ (fNorm N q),actual_light_transfer N J q w a h]
 have H:Gaussian.inner (lightPacket N w a) (column N q)=((-1:ℂ)^(q-1)/(q:ℂ))*Gaussian.inner (lightPacket N w a) (lightPacket N w a):=by rw [E,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,scale_right,O,add_zero]
 exact congrArg (fun z:ℂ=>fNorm N (J+q)*z) H
/-- The finite-N unit-source result. Gaussian positivity makes hG automatic for any nonzero projected light. -/
theorem actual_SPO_normalized(w:α→List ℕ)(a:α→ℂ)(h:∀i,wordCharge (w i)=q)(hq:0<q)(hR:J+q≤N)(M:P N)
 (E:column N q=C ((-1:ℂ)^(q-1)/(q:ℂ))*lightPacket N w a+M)
 (O:Gaussian.inner (lightPacket N w a) M=0)(hG:Gaussian.inner (lightPacket N w a) (lightPacket N w a)≠0):
 let A:=Gaussian.inner (lightPacket N w a*column N J) (column N (J+q))
 let G:=Gaussian.inner (lightPacket N w a) (lightPacket N w a)
 conj A*A/(fNorm N J*fNorm N (J+q)*G)=G*fNorm N (J+q)/((q:ℂ)^2*fNorm N q^2*fNorm N J):=by
 dsimp only
 rw [actual_SPO_transfer (J:=J) w a h (show q≤N by omega) M E O]
 simp only [map_div₀,map_mul,map_pow,map_neg,map_one,map_natCast,norm_real,inner_conj]
 have S:((-1:ℂ)^(q-1))^2=1:=by rw [pow_two,←mul_pow];norm_num
 rw [←sq]
 simp only [div_pow,mul_pow,S]
 field_simp [norm_nezero (show J≤N by omega),norm_nezero hR,norm_nezero (show q≤N by omega),hG,show (q:ℂ)≠0 by exact_mod_cast hq.ne'] <;>ring
#print axioms actual_SPO_transfer
#print axioms actual_SPO_normalized
end AdS5CFT4.Protected.GiantAllCut
