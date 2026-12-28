import Mathlib.Tactic
import AdS5CFT4.Protected.KKVectorKilling
/-! Arutyunov–Frolov hep-th/9811106 §3 eq.(3.16) is an independent 10d
linearized IIB action input for the off-diagonal metric B and the RR vector
φ. We project the *mixed* kinetic and mass terms rather than adopt the
diagonal masses: even at k=1 the metric by itself is not massless. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.RVector
def level(k:ℝ):ℝ:=(k+1)*(k+3)
def kinetic(n X Y:ℝ):ℝ:=X^2/4+4*n*Y^2
def mass(n B P:ℝ):ℝ:=(n+8)*B^2/2+16*n*B*P+8*n^2*P^2
def light(k B P:ℝ):ℝ:=B-4*(k+3)*P
def heavy(k B P:ℝ):ℝ:=B+4*(k+1)*P
def proca(m B F:ℝ):ℝ:=m*B^2/2+F^2/4
theorem source(n B P dB dP:ℝ):
 HasDerivAt (fun e=>mass n (B+e*dB) (P+e*dP))
 (((n+8)*B+16*n*P)*dB+16*n*(B+n*P)*dP) 0:=by
 let b:=((hasDerivAt_id' (0:ℝ)).mul_const dB).const_add B
 let p:=((hasDerivAt_id' (0:ℝ)).mul_const dP).const_add P
 apply (((((b.pow 2).const_mul (n+8)).div_const 2).add ((b.const_mul (16*n)).mul p)).add ((p.pow 2).const_mul (8*n^2))).congr_deriv
 simp;ring
/-- Uncontracted quadratic identity for every independent field/field-
strength component; multiplying by any Lorentzian sign and summing
retains it. It derives both masses, their kinetic weights and no mixing. -/
theorem diagonal {k:ℝ}(hk:1≤k)(B P X Y:ℝ):
 kinetic (level k) X Y+mass (level k) B P=
 ((k+1)/(2*(k+2)))*proca (k^2-1) (light k B P) (light k X Y)+
 ((k+3)/(2*(k+2)))*proca ((k+3)*(k+5)) (heavy k B P) (heavy k X Y):=by
 unfold kinetic mass level proca light heavy;field_simp [(by linarith:k+2≠0)] <;>ring
theorem independent {k:ℝ}(hk:1≤k){B P:ℝ}:light k B P=0 ∧ heavy k B P=0 ↔ B=0 ∧ P=0:=by
 constructor
 · rintro ⟨a,b⟩
   have h:8*(k+2)*P=0:=by unfold light at a;unfold heavy at b;linear_combination b-a
   have p: P=0:=(mul_eq_zero.mp h).resolve_left (by linarith)
   exact ⟨by simpa [light,p] using a,p⟩
 · rintro ⟨rfl,rfl⟩;simp [light,heavy]
theorem lowest_angular_mix {θ:ℝ}(hs:Real.sin θ≠0)(hc:Real.cos θ≠0)(B P X Y:ℝ):
 hodge θ=level 1*oneForm θ ∧
 kinetic 8 X Y+mass 8 B P= (1/3)*proca 0 (B-16*P) (X-16*Y)+
 (2/3)*proca 24 (B+8*P) (X+8*Y):=by
 refine ⟨?_,?_⟩
 · rw [vector_angular hs hc];norm_num [level]
 · convert diagonal (k:=1) (by norm_num) B P X Y using 1 <;>norm_num [level,light,heavy]
end AdS5CFT4.Protected.KK.RVector
#print axioms AdS5CFT4.Protected.KK.RVector.lowest_angular_mix
