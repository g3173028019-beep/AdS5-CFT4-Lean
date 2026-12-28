import AdS5CFT4.Perturbative.BMNSplitGeometric
import AdS5CFT4.Perturbative.BMNGeomLimit
/-! # BMN double-scaling limit of the actual unnormalized daughter overlap.
All four oscillating terms retain their exact finite geometric sums;
the resonance-safe analytic kernel avoids an invalid division at
coincident parent and daughter momentum. Exact finite-N inner product
orthogonalization and the interacting pp-wave string vertex are separate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open Complex Filter Finset GeometricLimit
open scoped Topology
def expRel (a:ℂ):ℂ:=if a=0 then 1 else (Complex.exp a-1)/a
theorem mean_limit {L:ℕ→ℕ} {t:ℕ→ℂ} {a:ℂ}
    (I:Tendsto (fun n=>(((L n+1:ℕ):ℂ))⁻¹) atTop (𝓝 0))
    (T:Tendsto t atTop (𝓝 0)) (A:Tendsto (fun n=>((L n+1:ℕ):ℂ)*t n) atTop (𝓝 a)):
    Tendsto (fun n=>expMean (L n) (t n)) atTop (𝓝 (expRel a)):=by
  unfold expRel
  by_cases E:a=0
  · subst a;simp only [if_pos rfl];exact resonant I A
  · rw [if_neg E];exact nonresonant E T A
theorem G_mean (L:ℕ) (t:ℂ):G L (Complex.exp t)=((L+1:ℕ):ℂ)*expMean L t:=by
  unfold G expMean
  simp_rw [Complex.exp_natCast_mul]
  have M:((L+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L)
  field_simp [M] <;>ring
theorem raw_exponential (J k:ℕ) (u v:ℂ):
    rawSplit J k (Complex.exp u) (Complex.exp v) =
      Complex.exp ((k+1:ℕ)*u)*(((J-k+1:ℕ):ℂ)*(Complex.exp v-1))*expMean (J-k) (u+v)+
      Complex.exp (-((k+2:ℕ):ℂ)*u)*(((J-k+1:ℕ):ℂ)*(Complex.exp v-1))*expMean (J-k) (-u+v)+
      Complex.exp ((k+1:ℕ)*u)*(((J-k+1:ℕ):ℂ)*(Complex.exp (-v)-1))*Complex.exp (-v)*expMean (J-k) (u-v)+
      Complex.exp (-((k+2:ℕ):ℂ)*u)*(((J-k+1:ℕ):ℂ)*(Complex.exp (-v)-1))*Complex.exp (-v)*expMean (J-k) (-u-v):=by
  rw [actual_geometric J k (Complex.exp_ne_zero u) (Complex.exp_ne_zero v)]
  simp only [←Complex.exp_neg,←Complex.exp_natCast_mul,←Complex.exp_add]
  simp only [←sub_eq_add_neg,G_mean,neg_mul,mul_neg]
  ring
/-- s is the scaled parent frequency in the daughter chain, b the
daughter frequency, c the phase accrued on its detached vacuum.
All sequence assumptions are ordinary convergences, not an interchange
of a perturbation series with a large-charge limit. -/
theorem raw_limit {J k:ℕ→ℕ} {u v:ℕ→ℂ} {s b c:ℂ}
    (I:Tendsto (fun n=>(((J n-k n+1:ℕ):ℂ))⁻¹) atTop (𝓝 0))
    (U:Tendsto u atTop (𝓝 0)) (V:Tendsto v atTop (𝓝 0))
    (S:Tendsto (fun n=>((J n-k n+1:ℕ):ℂ)*u n) atTop (𝓝 s))
    (B:Tendsto (fun n=>((J n-k n+1:ℕ):ℂ)*v n) atTop (𝓝 b))
    (C:Tendsto (fun n=>((k n+1:ℕ):ℂ)*u n) atTop (𝓝 c)):
    Tendsto (fun n=>rawSplit (J n) (k n) (Complex.exp (u n)) (Complex.exp (v n))) atTop
      (𝓝 (Complex.exp c*b*(expRel (s+b)-expRel (s-b))+
            Complex.exp (-c)*b*(expRel (-s+b)-expRel (-s-b)))):=by
  let L:=fun n=>J n-k n
  let M:ℕ→ℂ:=fun n=>((L n+1:ℕ):ℂ)
  have W₁:Tendsto (fun n=>u n+v n) atTop (𝓝 0):=by simpa using U.add V
  have W₂:Tendsto (fun n=>-u n+v n) atTop (𝓝 0):=by simpa using U.neg.add V
  have W₃:Tendsto (fun n=>u n-v n) atTop (𝓝 0):=by simpa using U.sub V
  have W₄:Tendsto (fun n=>-u n-v n) atTop (𝓝 0):=by simpa using U.neg.sub V
  have S₁:Tendsto (fun n=>M n*(u n+v n)) atTop (𝓝 (s+b)):=
    (S.add B).congr' (Eventually.of_forall fun n=>by unfold M L;ring)
  have S₂:Tendsto (fun n=>M n*(-u n+v n)) atTop (𝓝 (-s+b)):=
    (S.neg.add B).congr' (Eventually.of_forall fun n=>by unfold M L;ring)
  have S₃:Tendsto (fun n=>M n*(u n-v n)) atTop (𝓝 (s-b)):=
    (S.sub B).congr' (Eventually.of_forall fun n=>by unfold M L;ring)
  have S₄:Tendsto (fun n=>M n*(-u n-v n)) atTop (𝓝 (-s-b)):=
    (S.neg.sub B).congr' (Eventually.of_forall fun n=>by unfold M L;ring)
  have E₁:=mean_limit I W₁ S₁
  have E₂:=mean_limit I W₂ S₂
  have E₃:=mean_limit I W₃ S₃
  have E₄:=mean_limit I W₄ S₄
  have F₁:Tendsto (fun n=>M n*(Complex.exp (v n)-1)) atTop (𝓝 b):=scaled_exp V B
  have N: Tendsto (fun n=>M n*(-v n)) atTop (𝓝 (-b)):=
    B.neg.congr' (Eventually.of_forall fun n=>by unfold M L;ring)
  have NV:Tendsto (fun n=>-v n) atTop (𝓝 0):=by simpa using V.neg
  have F₂:=scaled_exp NV N
  have Q:Tendsto (fun n=>Complex.exp (-v n)) atTop (𝓝 1):=by
    change Tendsto (Complex.exp ∘ fun n=>-v n) atTop (𝓝 1)
    simpa only [Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp NV
  have P₁:= (Complex.continuous_exp.tendsto c).comp C
  have Y:Tendsto (fun n=> -((k n+2:ℕ):ℂ)*u n) atTop (𝓝 (-c)):=by
    have X:=(C.add U).neg
    rw [add_zero] at X
    exact X.congr' (Eventually.of_forall fun n=>by push_cast;ring)
  have P₂:= (Complex.continuous_exp.tendsto (-c)).comp Y
  have X₁:=(P₁.mul F₁).mul E₁
  have X₂:=(P₂.mul F₁).mul E₂
  have X₃:=((P₁.mul F₂).mul Q).mul E₃
  have X₄:=((P₂.mul F₂).mul Q).mul E₄
  have R:=((X₁.add X₂).add X₃).add X₄
  have H:Complex.exp c*b*expRel (s+b)+Complex.exp (-c)*b*expRel (-s+b)+
      Complex.exp c*(-b)*1*expRel (s-b)+Complex.exp (-c)*(-b)*1*expRel (-s-b)=
      Complex.exp c*b*(expRel (s+b)-expRel (s-b))+
      Complex.exp (-c)*b*(expRel (-s+b)-expRel (-s-b)):=by ring
  rw [H] at R
  apply R.congr'
  apply Eventually.of_forall
  intro n
  exact (raw_exponential (J n) (k n) (u n) (v n)).symm
end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.raw_limit
