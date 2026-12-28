import AdS5CFT4.SUSY.HarmonicPairScale
/-! Physical per-site center weight from actual scaling of
a†,b†,c† by z,z⁻¹,z respectively. Every local bilinear preserves
this weight, including both chiralities of the supercharges. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical

def siteFactor (z : ℂ) (s t : Bool) : ℂ := if s=t then z else 1
def bPhase (z : ℂ) (s : Bool) (q : Bool×BI) : ℂ :=
  match q.2 with
  | .inl _ => siteFactor z s q.1
  | .inr _ => (siteFactor z s q.1)⁻¹
def fPhase (z : ℂ) (s : Bool) (q : Bool×Fin 4) : ℂ := siteFactor z s q.1
def centerPhase (z : ℂ) (s : Bool) : PairOp := phase (bPhase z s) (fPhase z s)

lemma factor_ne_zero {z : ℂ} (h : z≠0) (s t : Bool) : siteFactor z s t≠0 := by
  by_cases e:s=t <;> simp [siteFactor,e,h]

private lemma inverse_cancel {A : Type*} [AddCommGroup A] [Module ℂ A]
    {c : ℂ} (hc : c≠0) {x y : A} (h : x=c⁻¹ • y) :
    y=c • x := by rw [h,smul_smul,mul_inv_cancel₀ hc,one_smul]

lemma center_U (z : ℂ) (hz : z≠0) (s t : Bool) (i : SI) :
    centerPhase z s * U t i = siteFactor z s t • (U t i * centerPhase z s) := by
  rcases i with (i|i)
  · rcases i with (i|i)
    · exact phase_BC (bPhase z s) (fPhase z s) t (.inl i)
    · have H : BA t (.inr i)*centerPhase z s = (siteFactor z s t)⁻¹ • (centerPhase z s*BA t (.inr i)) :=
        phase_BA (bPhase z s) (fPhase z s) t (.inr i)
      exact inverse_cancel (A:=PairOp) (factor_ne_zero hz s t) H
  · exact phase_FC (bPhase z s) (fPhase z s) t i

lemma center_V (z : ℂ) (hz : z≠0) (s t : Bool) (i : SI) :
    V t i * centerPhase z s = siteFactor z s t • (centerPhase z s * V t i) := by
  rcases i with (i|i)
  · rcases i with (i|i)
    · exact phase_BA (bPhase z s) (fPhase z s) t (.inl i)
    · have H0 : centerPhase z s*BC t (.inr i) = (siteFactor z s t)⁻¹ • (BC t (.inr i)*centerPhase z s) :=
        phase_BC (bPhase z s) (fPhase z s) t (.inr i)
      have H := inverse_cancel (A:=PairOp) (factor_ne_zero hz s t) H0
      change -BC t (.inr i) * centerPhase z s = siteFactor z s t • (centerPhase z s * -BC t (.inr i))
      apply LinearMap.ext
      intro v
      change -(BC t (.inr i) (centerPhase z s v)) = siteFactor z s t • centerPhase z s (-(BC t (.inr i) v))
      rw [map_neg,smul_neg]
      exact congrArg Neg.neg (congrArg (fun M : PairOp => M v) H)
  · exact phase_FA (bPhase z s) (fPhase z s) t i

theorem center_local (z : ℂ) (hz : z≠0) (s t : Bool) (i j : SI) :
    centerPhase z s * E t i j = E t i j * centerPhase z s := by
  unfold E
  rw [←mul_assoc,center_U z hz,smul_mul_assoc,mul_assoc,←mul_smul_comm,←center_V z hz,mul_assoc]

theorem center_global (z : ℂ) (hz : z≠0) (s : Bool) (i j : SI) :
    centerPhase z s * totalE i j = totalE i j * centerPhase z s := by
  unfold totalE
  rw [mul_add,add_mul,center_local z hz,center_local z hz]

#print axioms center_local
#print axioms center_global
end AdS5CFT4.SUSY.HarmonicPair
