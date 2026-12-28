import AdS5CFT4.SUSY.CoulombMassiveHelicity
import AdS5CFT4.SUSY.Ward
/-! Actual 6d (1,1) nonchiral on-shell Grassmann algebra
with 2+2 generators per leg, inducing the massive 4d
half-BPS external supermultiplet. Both sectors live in
one exterior algebra so all inter-leg and inter-sector
signs are true CAR. The little-group epsilon contraction
is an actual matrix factor of the momentum bispinor. -/
noncomputable section
open Matrix BigOperators Finset
namespace AdS5CFT4.SUSY.CoulombHelicity
open AdS5CFT4.SUSY.TensorSpin

abbrev Frames(n:ℕ):=Fin 2→Fin n→Lambda
abbrev Legs(n:ℕ):=(Fin n×Fin 2×Fin 2)→ℂ
abbrev Poly(n:ℕ):=ExteriorAlgebra ℂ (Legs n)
variable {n:ℕ}

def chargeVec(L:Frames n)(s:Fin 2)(a:Fin 4):Legs n:=
 fun itb=>if itb.2.1=s then L s itb.1 a itb.2.2 else 0
def chargeDual(L:Frames n)(s:Fin 2)(a:Fin 4):Module.Dual ℂ (Legs n):=
 ∑i:Fin n,∑b:Fin 2,∑c:Fin 2,
  (eps2 b c*L s i a c) • LinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n×Fin 2×Fin 2=>ℂ) (i,s,b)
def Q(L:Frames n)(s:Fin 2)(a:Fin 4)(Ψ:Poly n):Poly n:=
 ExteriorAlgebra.ι ℂ (chargeVec L s a)*Ψ
def D(L:Frames n)(s:Fin 2)(a:Fin 4):Poly n→ₗ[ℂ]Poly n:=
 CliffordAlgebra.contractLeft (chargeDual L s a)
def totalBracket(L:Frames n)(s:Fin 2)(a b:Fin 4):ℂ:=∑i:Fin n,bracket (L s i) a b
lemma actual_bracket_entry(L:Lambda)(a b:Fin 4):
 bracket L a b=∑i:Fin 2,∑j:Fin 2,L a i*eps2 i j*L b j:=by
 simp [bracket,Matrix.mul_apply,Fin.sum_univ_two];ring
theorem actual_dual_pair(L:Frames n)(s t:Fin 2)(a b:Fin 4):
 chargeDual L t b (chargeVec L s a)=(if s=t then totalBracket L s a b else 0):=by
 classical
 by_cases H:s=t
 · subst t
   unfold chargeDual totalBracket
   simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,chargeVec,if_pos rfl]
   apply sum_congr rfl;intro i _
   rw [actual_bracket_entry]
   apply sum_congr rfl;intro j _
   apply sum_congr rfl;intro k _
   simp;ring
 · simp [chargeDual,chargeVec,H,Ne.symm H]
theorem actual_mixed_CAR(L:Frames n)(s t:Fin 2)(a b:Fin 4)(Ψ:Poly n):
 Q L s a (D L t b Ψ)+D L t b (Q L s a Ψ)=
  (if s=t then totalBracket L s a b else 0) • Ψ:=by
 unfold Q D
 rw [CliffordAlgebra.contractLeft_ι_mul,actual_dual_pair]
 abel
theorem actual_QQ(L:Frames n)(s t:Fin 2)(a b:Fin 4)(Ψ:Poly n):
 Q L s a (Q L t b Ψ)+Q L t b (Q L s a Ψ)=0:=by
 unfold Q
 rw [←mul_assoc,←mul_assoc,←add_mul,ExteriorAlgebra.ι_add_mul_swap,zero_mul]
theorem actual_DD(L:Frames n)(s t:Fin 2)(a b:Fin 4)(Ψ:Poly n):
 D L s a (D L t b Ψ)+D L t b (D L s a Ψ)=0:=by
 exact add_eq_zero_iff_eq_neg.mpr (CliffordAlgebra.contractLeft_comm _ _ _)

-- Physical chiral and antichiral momentum readout on actual
-- factor frames, without assuming CAR or conservation.
def framesPhysical(L:Frames n)(p:Fin n→Momentum6):Prop:=
 ∀i,bracket (L 0 i)=z6 (p i)∧bracket (L 1 i)=dual (z6 (p i))
def chiralMomentum(p:Fin n→Momentum6)(s:Fin 2):M4:=
 ∑i:Fin n,if s=0 then z6 (p i) else dual (z6 (p i))
theorem actual_physical_bracket(L:Frames n)(p:Fin n→Momentum6)(H:framesPhysical L p)
 (s t:Fin 2)(a b:Fin 4)(Ψ:Poly n):
 Q L s a (D L t b Ψ)+D L t b (Q L s a Ψ)=
  (if s=t then chiralMomentum p s a b else 0) • Ψ:=by
 rw [actual_mixed_CAR]
 congr 1
 by_cases E:s=t
 · rw [if_pos E,if_pos E]
   unfold totalBracket chiralMomentum
   simp only [Matrix.sum_apply]
   apply sum_congr rfl;intro i _
   fin_cases s
   · simpa using congrArg (fun A:M4=>A a b) (H i).1
   · simpa using congrArg (fun A:M4=>A a b) (H i).2
 · rw [if_neg E,if_neg E]
#print axioms actual_mixed_CAR
#print axioms actual_QQ
#print axioms actual_DD
#print axioms actual_physical_bracket
end AdS5CFT4.SUSY.CoulombHelicity
