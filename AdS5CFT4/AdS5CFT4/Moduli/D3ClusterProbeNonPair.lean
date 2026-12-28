import AdS5CFT4.Moduli.D3ClusterProbeSexticPhysical

/-! The first genuinely non-pair-additive term of the classical probe
sits at order six. The two-dimensional sum counts ORDERED distinct
source labels; a given unordered pair contributes twice. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Finset Filter Set Real
open scoped Topology BigOperators

def crossResidue {K:ℕ}(w:Fin K→ℝ):ℝ:=
    ∑i,∑j∈(univ.erase i),w i*w j

theorem actual_residue_cross {K:ℕ}(w:Fin K→ℝ):
    (∑i,w i)^2-∑i,w i^2=crossResidue w:=by
  unfold crossResidue
  have h (i:Fin K): (∑j∈(univ.erase i),w i*w j)+w i^2=∑j,w i*w j:=by
    simpa [pow_two] using sum_erase_add (univ:Finset (Fin K)) (fun j=>w i*w j) (mem_univ i)
  have e:=congrArg (fun f:Fin K→ℝ=>∑i,f i) (funext h)
  change (∑i,((∑j∈univ.erase i,w i*w j)+w i^2))=∑i,∑j,w i*w j at e
  rw [sum_add_distrib] at e
  rw [pow_two,sum_mul]
  simp_rw [mul_sum]
  linarith

theorem true_non_pair_coeff {K:ℕ}(gs α:ℝ)(w:Fin K→ℝ):
    coeff6 gs α (∑i,w i)-∑i,coeff6 gs α (w i)=gs*crossResidue w/(32*π^3):=by
  have E:=actual_residue_cross w
  unfold coeff6
  rw [sum_add_distrib]
  simp only [←sum_div,←mul_sum]
  rw [←E]
  ring

theorem cross_nonnegative {K:ℕ}(w:Fin K→ℝ)(h:∀i,0≤w i):
    0≤crossResidue w:=by
  unfold crossResidue
  exact sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (h i) (h j)

theorem true_cross_positive {K:ℕ}(w:Fin K→ℝ)(h:∀i,0≤w i)
    {a b:Fin K}(ab:a≠b)(ha:0<w a)(hb:0<w b):0<crossResidue w:=by
  unfold crossResidue
  have A:0<w a*w b:=mul_pos ha hb
  have B:w a*w b≤∑j∈univ.erase a,w a*w j:=
    single_le_sum (fun j _=>mul_nonneg (h a) (h j)) (mem_erase.mpr ⟨Ne.symm ab,mem_univ _⟩)
  have C:(∑j∈univ.erase a,w a*w j)≤∑i,∑j∈univ.erase i,w i*w j:=
    single_le_sum (fun i _=>sum_nonneg fun j _=>mul_nonneg (h i) (h j)) (mem_univ a)
  exact A.trans_le (B.trans C)

theorem actual_stack_residue_nonnegative {K:ℕ}(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix):
    ∀i,0≤stackResidue m v p i:=fun i=>by unfold stackResidue;positivity

theorem actual_stack_cross_positive {K:ℕ}(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)
    (reg:∀i,p≠v i){a b:Fin K}(ab:a≠b)(ha:0<m a)(hb:0<m b):
    0<crossResidue (stackResidue m v p):=by
  apply true_cross_positive _ (actual_stack_residue_nonnegative m v p) ab
  · unfold stackResidue
    exact div_pos (by exact_mod_cast ha) (pow_pos (rootM_pos (reg a)) 4)
  · unfold stackResidue
    exact div_pos (by exact_mod_cast hb) (pow_pos (rootM_pos (reg b)) 4)

#print axioms actual_residue_cross
#print axioms true_non_pair_coeff
#print axioms actual_stack_cross_positive
end AdS5CFT4.Moduli.Multi
