import AdS5CFT4.Localization.SelectedJointPermutation
import AdS5CFT4.Localization.JointHermitePositive
import AdS5CFT4.Localization.SelectedHermiteIntegral
/-! Actual direct/exchange joint insertion for an arbitrary injective
finite occupation list, especially the B/C/D half-oscillator sea.
The common Gaussian orbital L1 and gap-majorant results are reused
by a proved embedding of the chosen orbitals into a finite bound;
the original selected Slater measure and norms are retained. -/
open MeasureTheory ProbabilityTheory Finset Matrix Real
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
open SelectedHermiteIntegral
def bound{N:ℕ}(ν:Fin N→ℕ):ℕ:=1+∑i,ν i
def idx{N:ℕ}(ν:Fin N→ℕ)(i:Fin N):Fin (bound ν):=
  ⟨ν i,by unfold bound;have H:=single_le_sum (f:=ν) (fun i _↦Nat.zero_le (ν i)) (mem_univ i);omega⟩
lemma idx_injective{N:ℕ}{ν:Fin N→ℕ}(V:Function.Injective ν):Function.Injective (idx ν):=by
  intro a b H
  exact V (congrArg Fin.val H)
def orb{N:ℕ}(ν:Fin N→ℕ)(a b:Fin N)(x:ℝ):ℝ:=
  JointHermite.orbitalPair (idx ν a) (idx ν b) x
lemma orb_read{N:ℕ}(ν:Fin N→ℕ)(a b:Fin N)(x:ℝ):
    orb ν a b x=(hermiteR (ν a)).eval x*(hermiteR (ν b)).eval x/(ν a).factorial:=rfl
lemma orb_int{N:ℕ}(ν:Fin N→ℕ)(a b:Fin N):Integrable (orb ν a b) stdGaussian:=
  JointHermite.orbital_integrable _ _
lemma orb_integral{N:ℕ}{ν:Fin N→ℕ}(V:Function.Injective ν)(a b:Fin N):
    (∫x,orb ν a b x ∂stdGaussian)=if a=b then 1 else 0:=by
  unfold orb
  rw [JointHermite.orbital_integral]
  simp [ (idx_injective V).eq_iff]
def admissible{N:ℕ}(ν:Fin N→ℕ)(f:ℝ×ℝ→ℝ):Prop:=
  ∀a b c d:Fin N,Integrable (fun p:ℝ×ℝ↦f p*orb ν a b p.1*orb ν c d p.2) (stdGaussian.prod stdGaussian)
lemma gap_admissible{N:ℕ}(ν:Fin N→ℕ)(g:ℝ→ℝ)(M:Measurable g){C:ℝ}(C0:0≤C)
    (D:∀z,|g z|≤C*(1+z^2)):
    admissible ν (fun p↦g (p.1-p.2)):=by
  intro a b c d
  exact JointHermite.gap_admissible (bound ν) g M C0 D (idx ν a) (idx ν b) (idx ν c) (idx ν d)
def gram{N:ℕ}(ν:Fin N→ℕ)(f:ℝ×ℝ→ℝ)(a b c d:Fin N):ℝ:=
  ∫p:ℝ×ℝ,f p*orb ν a b p.1*orb ν c d p.2 ∂stdGaussian.prod stdGaussian
lemma det_expansion{N:ℕ}(ν:Fin N→ℕ)(x:cartan N):
    (SelectedHermiteIntegral.slater ν x).det=
      ∑p:Equiv.Perm (Fin N),eps p*∏i,(hermiteR (ν (p i))).eval (x i):=by
  rw [←Matrix.det_transpose,Matrix.det_apply']
  rfl
lemma weight_expansion{N:ℕ}(ν:Fin N→ℕ)(x:cartan N):
    weight ν x=norms ν*∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),
        eps p*eps q*∏i,orb ν (p i) (q i) (x i):=by
  rw [weight,pow_two,det_expansion]
  simp_rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  have H:=Equiv.prod_comp p (fun i:Fin N↦((ν i).factorial:ℝ))
  change (∏i,((ν (p i)).factorial:ℝ))=norms ν at H
  simp_rw [orb_read]
  rw [prod_div_distrib,H,prod_mul_distrib]
  field_simp [(norms_positive ν).ne']
  <;>ring
def sector{N:ℕ}(ν:Fin N→ℕ)(f:ℝ×ℝ→ℝ)(j k:Fin N)
    (p q:Equiv.Perm (Fin N))(x:cartan N):ℝ:=
  eps p*eps q*(f (x j,x k)*∏i,orb ν (p i) (q i) (x i))
lemma sector_int(n:ℕ)(ν:Fin (n+2)→ℕ)(f:ℝ×ℝ→ℝ)(F:admissible ν f)
    (j:Fin (n+2))(l:Fin (n+1))(p q:Equiv.Perm (Fin (n+2))):
    Integrable (sector ν f j (j.succAbove l) p q) (gaussianCartan (n+2)):=
  (JointHermite.joined_integrable n j l f (fun i↦orb ν (p i) (q i)) (F _ _ _ _)
    (fun i↦orb_int _ _ _)).const_mul _
lemma sector_value(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν)(f:ℝ×ℝ→ℝ)
    (j:Fin (n+2))(l:Fin (n+1))(p q:Equiv.Perm (Fin (n+2))):
    (∫x,sector ν f j (j.succAbove l) p q x ∂gaussianCartan (n+2))=
        permRow n (gram ν f) j l p q:=by
  unfold sector permRow gram
  rw [integral_const_mul,JointHermite.joined_integral]
  simp_rw [orb_integral V]
  ring
lemma marked_expand(n:ℕ)(ν:Fin (n+2)→ℕ)(f:ℝ×ℝ→ℝ)(j:Fin (n+2))(l:Fin (n+1))
    (x:cartan (n+2)):
    weight ν x*f (x j,x (j.succAbove l))=norms ν*
      ∑p:Equiv.Perm (Fin (n+2)),∑q:Equiv.Perm (Fin (n+2)),sector ν f j (j.succAbove l) p q x:=by
  rw [weight_expansion,mul_assoc]
  congr 1
  simp_rw [sum_mul]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  unfold sector
  ring
lemma marked_int(n:ℕ)(ν:Fin (n+2)→ℕ)(f:ℝ×ℝ→ℝ)(F:admissible ν f)
    (j:Fin (n+2))(l:Fin (n+1)):
    Integrable (fun x:cartan (n+2)↦weight ν x*f (x j,x (j.succAbove l))) (gaussianCartan (n+2)):=by
  simp_rw [marked_expand]
  exact (integrable_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦sector_int n ν f F j l p q))).const_mul _
def directExchange{N:ℕ}(ν:Fin N→ℕ)(f:ℝ×ℝ→ℝ)(a b:Fin N):ℝ:=
  gram ν f a a b b-gram ν f a b b a
lemma marked_value(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν)(f:ℝ×ℝ→ℝ)(F:admissible ν f)
    (j:Fin (n+2))(l:Fin (n+1)):
    (∫x:cartan (n+2),weight ν x*f (x j,x (j.succAbove l)) ∂gaussianCartan (n+2))/part ν=
      (∑p:Equiv.Perm (Fin (n+2)),directExchange ν f (p j) (p (j.succAbove l)))/((n+2).factorial:ℝ):=by
  simp_rw [marked_expand]
  rw [integral_const_mul,integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦sector_int n ν f F j l p q))]
  simp_rw [integral_finsetSum _ (fun q _↦sector_int n ν f F _ _ _ _),sector_value n ν V,sum_rows]
  simp only [directExchange]
  rw [part_exact ν V]
  field_simp [(norms_positive ν).ne',Nat.factorial_ne_zero]
  <;>ring
#print axioms marked_int
#print axioms marked_value
end AdS5CFT4.Localization.SelectedJoint
