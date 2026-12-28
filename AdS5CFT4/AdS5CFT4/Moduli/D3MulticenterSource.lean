import AdS5CFT4.Moduli.D3MulticenterFive

/-! Cartesian D3 five-form stress for an arbitrary transverse gradient,
including all non-diagonal transverse entries. Uses actual sorted
four-form contractions, without rotating the gradient or assuming that
H is radial. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.RR.Multi
open BigOperators
def co (i j:IX) (a b:Fin 6) : ℤ :=
  sparse i j (E a) (E b)+eps b*sparse i j (E a) (M b)+
  eps a*sparse i j (M a) (E b)+eps a*eps b*sparse i j (M a) (M b)
def intD (p:Prop) [Decidable p] : ℤ := if p then 1 else 0
def predCo (i j:IX) (a b:Fin 6):ℤ :=
  if i.val<4 then if j.val<4 then -eta i*intD (i=j)*intD (a=b) else 0 else
  if j.val<4 then 0 else intD (i=j)*intD (a=b)-
    intD (i=ti a)*intD (j=ti b)-intD (i=ti b)*intD (j=ti a)

theorem inner_combine {k:ℕ} (a b:ℝ) (u v x y:Form k) :
    inducedInner (fun i↦u i+a*v i) (fun i↦x i+b*y i)=inducedInner u x+b*inducedInner u y+
    a*inducedInner v x+a*b*inducedInner v y := by
  simp only [inducedInner,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem interior_one (i:IX) (a:Fin 6) (J:Sub 4) :
    interior i (oneFlux a) J=interior i (volumeGen (E a)) J+
      (eps a:ℝ)*interior i (volumeGen (M a)) J := by
  unfold interior; split <;> simp [oneFlux] <;> ring

theorem pair_contract (i j:IX) (a b:Fin 6) :
    inducedInner (interior i (oneFlux a)) (interior j (oneFlux b))=(co i j a b:ℝ) := by
  unfold co; push_cast
  rw [funext (interior_one i a),funext (interior_one j b),inner_combine]
  simp only [sparse_contract]

theorem interior_sum (i:IX) (v:Fin 6→ℝ) (J:Sub 4) :
    interior i (fullFlux v) J=∑a,v a*interior i (oneFlux a) J := by
  unfold interior; split <;> simp [fullFlux,Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring

theorem inner_weighted {k:ℕ} (v w:Fin 6→ℝ) (U V:Fin 6→Form k) :
    inducedInner (fun i↦∑a,v a*U a i) (fun i↦∑b,w b*V b i)=
    ∑a,∑b,v a*w b*inducedInner (U a) (V b) := by
  unfold inducedInner
  simp only [Finset.sum_mul,Finset.mul_sum]
  induction (Finset.univ:Finset (Sub k)) using Finset.induction_on with
  | empty => simp
  | @insert J s h ih =>
    simp only [Finset.sum_insert h,ih,Finset.sum_add_distrib,←add_assoc]; congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring

def stress (v:Fin 6→ℝ) (i j:IX) := ((Fintype.card (Equiv.Perm (Fin 4)):ℕ):ℝ)*
  inducedInner (interior i (fullFlux v)) (interior j (fullFlux v))/96

theorem raw_stress (v:Fin 6→ℝ) (i j:IX):
    stress v i j=(∑a,∑b,v a*v b*(co i j a b:ℝ))/4 := by
  unfold stress
  rw [funext (interior_sum i v),funext (interior_sum j v),inner_weighted]
  simp only [pair_contract]
  rw [show Fintype.card (Equiv.Perm (Fin 4))=24 by rw [Fintype.card_perm]; decide]; norm_num; ring

#print axioms raw_stress
end AdS5CFT4.Moduli.IIB.RR.Multi
