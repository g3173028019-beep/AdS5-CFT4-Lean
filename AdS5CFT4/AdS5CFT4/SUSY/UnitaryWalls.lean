import AdS5CFT4.SUSY.QuarterBPS

/-! # Two independently measured positivity walls for general SU(4) weights
Removing the projective center separates the upper and lower flavor bounds.
These are necessary odd-root positivity walls and their exact annihilation
tests; no classification of long multiplets, first-level descendant gaps,
spin constraints or interacting multiplicities is asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.BPS
open scoped Matrix

def west (α : Fin 2) : Roots := (1,α,0)
def east (α : Fin 2) : Roots := (0,α,1)
def westCartan : SMat := (1/2:ℂ) • ((3:ℂ) • h0+(2:ℂ) • h1+h2+1)
def eastCartan : SMat := (1/2:ℂ) • (h0+(2:ℂ) • h1+(3:ℂ) • h2-1)

private theorem identity_slots :
    (1:SMat)=∑ i : Fin 2, (diagEntry (tP i)+diagEntry (tM i)+diagEntry (fP i)+diagEntry (fM i)) := by
  calc
    _ = ∑ i : IX, diagEntry i := Matrix.sum_single_one.symm
    _ = _ := by
      simp only [Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_two]
      simp only [tP,tM,show fP 0=(.inr (0:Fin 4):IX) from rfl,
        show fP 1=(.inr (1:Fin 4):IX) from rfl, show fM 0=(.inr (2:Fin 4):IX) from rfl,
        show fM 1=(.inr (3:Fin 4):IX) from rfl]
      abel

theorem west_sum : ∑ α, ac (west α)=energy-westCartan := by
  unfold westCartan; rw [identity_slots]
  simp only [Fin.sum_univ_two,ac_formula,energy,h0,h1,h2]
  norm_num [west,ts,fs,sg]; module

theorem east_sum : ∑ α, ac (east α)=energy-eastCartan := by
  unfold eastCartan; rw [identity_slots]
  simp only [Fin.sum_univ_two,ac_formula,energy,h0,h1,h2]
  norm_num [east,ts,fs,sg]; module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (R : RadialRepresentation V)

/-- Complex linearity identifies triviality of the real iI center with
triviality of its complexification. -/
theorem radial_center (R : RadialRepresentation V) :
    R.op (Complex.I • (1:SMat))=0 ↔ R.op (1:SMat)=0 := by
  rw [map_smul,smul_eq_zero]; simp

def westLevel (a b c : ℕ) : ℝ := (3*(a:ℝ)+2*b+c)/2
def eastLevel (a b c : ℕ) : ℝ := ((a:ℝ)+2*b+3*c)/2

theorem levels_on_state {v : V} {a b c : ℕ} (w : Labels R v a b c) (central : R.op (1:SMat)=0) :
    R.op westCartan v=(westLevel a b c:ℂ) • v ∧
    R.op eastCartan v=(eastLevel a b c:ℂ) • v := by
  constructor <;> simp only [westCartan,eastCartan,map_smul,map_add,map_sub,
    LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,w.1,w.2.1,w.2.2,central,
    LinearMap.zero_apply,add_zero,sub_zero,westLevel,eastLevel] <;> push_cast <;> module

theorem joint_walls {v : V} (hv : v≠0) {a b c : ℕ} {Δ : ℝ} (w : Labels R v a b c)
    (central : R.op (1:SMat)=0) (en : R.op energy v=(Δ:ℂ) • v) :
    max (westLevel a b c) (eastLevel a b c)≤Δ ∧
    (Δ=westLevel a b c ↔ ∀α, R.op (raising (west α)) v=0 ∧ R.op (partner (west α)) v=0) ∧
    (Δ=eastLevel a b c ↔ ∀α, R.op (raising (east α)) v=0 ∧ R.op (partner (east α)) v=0) := by
  obtain ⟨hw,he⟩:=levels_on_state R w central
  have mw : ∑ α, ac (west α)=(↑(1:ℝ):ℂ) • (energy-westCartan) := by simpa using west_sum
  have me : ∑ α, ac (east α)=(↑(1:ℝ):ℂ) • (energy-eastCartan) := by simpa using east_sum
  exact ⟨max_le (family_bound R west westCartan (by norm_num : (0:ℝ)<1) mw hv en hw)
    (family_bound R east eastCartan (by norm_num : (0:ℝ)<1) me hv en he),
    family_short R west westCartan (by norm_num : (0:ℝ)<1) mw hv en hw,
    family_short R east eastCartan (by norm_num : (0:ℝ)<1) me hv en he⟩

/-- Both oriented walls can be saturated on a nonzero eigenstate only
when the two outer Dynkin labels agree. -/
theorem simultaneous_requires_symmetric_weight {v : V} (hv : v≠0) {a b c : ℕ} {Δ : ℝ}
    (w : Labels R v a b c) (central : R.op (1:SMat)=0) (en : R.op energy v=(Δ:ℂ) • v)
    (hw : ∀α, R.op (raising (west α)) v=0 ∧ R.op (partner (west α)) v=0)
    (he : ∀α, R.op (raising (east α)) v=0 ∧ R.op (partner (east α)) v=0) :
    a=c := by
  obtain ⟨_,hW,hE⟩:=joint_walls R hv w central en
  have e := (hW.mpr hw).symm.trans (hE.mpr he)
  unfold westLevel eastLevel at e
  exact_mod_cast (by linarith : (a:ℝ)=(c:ℝ))

#print axioms joint_walls
#print axioms simultaneous_requires_symmetric_weight
end AdS5CFT4.SUSY.Super.BPS
