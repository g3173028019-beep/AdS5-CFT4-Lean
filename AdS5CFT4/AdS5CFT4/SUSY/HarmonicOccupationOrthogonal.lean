import AdS5CFT4.SUSY.HarmonicPhysicalGram
/-! Distinct genuine two-site occupations are orthogonal in the
transported measured Gram: a single actual real mode phase
distinguishes any different bosonic exponent or exterior
occupation. This uses actual phase action and adjoint, not a
postulated Gram on the marked pair labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset
open scoped Classical BigOperators

local instance : LinearOrder (Bool×Fin 4) := LinearOrder.lift' (Fintype.equivFin (Bool×Fin 4)) (Fintype.equivFin _).injective

def probe {ι:Type*} [DecidableEq ι] (q:ι) (i:ι):ℂ:=if i=q then 2 else 1

lemma bProbe_weight (q:Bool×BI) (m:Bool×BI→₀ℕ):
    bWeight (probe q) m=(2:ℂ)^m q := by
  unfold bWeight
  rw [prod_eq_single q]
  · simp [probe]
  · intro i _ H;simp [probe,H]
  · intro H;simp [probe,Finsupp.notMem_support_iff.mp H]

lemma readFer_injective (s:Finset (Bool×Fin 4)):Function.Injective (readFer s) :=
  (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm s).2).injective

lemma readFer_range (s:Finset (Bool×Fin 4)) (q:Bool×Fin 4):
    q∈s ↔ ∃i:Fin s.card,readFer s i=q := by
  exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
    (Set.powersetCard.prodEquiv.symm s).2 q).symm

lemma fProbe_weight (q:Bool×Fin 4) (s:Finset (Bool×Fin 4)):
    fWeight (probe q) s=if q∈s then 2 else 1 := by
  unfold fWeight
  by_cases H:q∈s
  · obtain ⟨j,J⟩:=(readFer_range s q).mp H
    rw [prod_eq_single j,if_pos H,J]
    · simp [probe]
    · intro k _ h
      have E:readFer s k≠q:=by intro C;apply h;exact readFer_injective s (C.trans J.symm)
      simp [probe,E]
    · simp
  · rw [if_neg H]
    apply prod_eq_one
    intro i _
    have E:readFer s i≠q:=fun J=>H ((readFer_range s q).mpr ⟨i,J⟩)
    simp [probe,E]

lemma bos_test_eval (q:Bool×BI) (o:Occ):
    phase (probe q) (fun _=>1) (basis o)=(2:ℂ)^o.1 q • basis o := by
  rw [actual_phase_diagonal,bProbe_weight]
  simp [fWeight]

lemma fer_test_eval (q:Bool×Fin 4) (o:Occ):
    phase (fun _=>1) (probe q) (basis o)=(if q∈o.2 then (2:ℂ) else 1) • basis o := by
  rw [actual_phase_diagonal,fProbe_weight]
  simp [bWeight]

lemma probe_star {ι:Type*} [DecidableEq ι] (q i:ι):star (probe q i)=probe q i := by
  by_cases H:i=q <;> simp [probe,H]

lemma orthogonal_of_eigen (A:PairOp) (h:Adj A A) (u v:Occ) (c₁ c₂:ℂ)
    (R:star c₁=c₁) (E:A (basis u)=c₁ • basis u) (F:A (basis v)=c₂ • basis v)
    (N:c₁≠c₂) : gram (basis u) (basis v)=0 := by
  have J:=h (basis u) (basis v)
  rw [E,F,gram_smul_left,gram_smul_right,R] at J
  exact (mul_eq_zero.mp (show (c₁-c₂)*gram (basis u) (basis v)=0 by rw [sub_mul,J,sub_self])).resolve_left (sub_ne_zero.mpr N)

theorem occupation_orthogonal (u v:Occ) (h:u≠v):gram (basis u) (basis v)=0 := by
  by_cases H:u.1=v.1
  · have E:u.2≠v.2:=fun F=>h (Prod.ext H F)
    obtain ⟨q,Q⟩:∃q:Bool×Fin 4,¬(q∈u.2↔q∈v.2) := by
      by_contra! J;exact E (Finset.ext J)
    refine orthogonal_of_eigen (phase (fun _=>1) (probe q))
      (real_phase_Adj _ _ (by simp) (probe_star q)) u v _ _ ?_
      (fer_test_eval q u) (fer_test_eval q v) ?_
    · split <;> simp
    · by_cases A:q∈u.2 <;> by_cases B:q∈v.2 <;> simp [A,B] at Q ⊢
  · obtain ⟨q,Q⟩:∃q:Bool×BI,u.1 q≠v.1 q := by
      by_contra! J;exact H (Finsupp.ext J)
    refine orthogonal_of_eigen (phase (probe q) (fun _=>1))
      (real_phase_Adj _ _ (probe_star q) (by simp)) u v _ _ (by simp)
      (bos_test_eval q u) (bos_test_eval q v) ?_
    intro E
    have J:(2:ℝ)^u.1 q=(2:ℝ)^v.1 q:=by exact_mod_cast E
    exact Q ((pow_right_strictMono₀ (by norm_num:(1:ℝ)<2)).injective J)

def normWeight (o:Occ):ℝ:=(gram (basis o) (basis o)).re
lemma normWeight_pos(o:Occ):0<normWeight o:=gram_positive _ (basis.ne_zero o)

lemma gram_self_real (o:Occ):gram (basis o) (basis o)=(normWeight o:ℂ) := by
  apply Complex.ext
  · rfl
  · have H:=congrArg Complex.im (gram_hermitian (basis o) (basis o))
    simp only [Complex.star_def,Complex.conj_im] at H
    change (gram (basis o) (basis o)).im=0
    linarith

theorem gram_basis_read (u v:Occ):
    gram (basis u) (basis v)=if u=v then (normWeight u:ℂ) else 0 := by
  by_cases H:u=v
  · subst v;rw [if_pos rfl,gram_self_real]
  · rw [if_neg H,occupation_orthogonal _ _ H]

#print axioms occupation_orthogonal
#print axioms gram_basis_read
end AdS5CFT4.SUSY.HarmonicPair
