import AdS5CFT4.Localization.WallHiggsWick
/-! T[SU(2)] Higgs moment maps, selected true two- and three-point
color contraction sums. For each bilinear at site i, Q carries
index b_i and tilde Q carries a_i. Every Wick permutation p
connects Q_i to tilde Q_{p(i)} with the literal flavor delta
and an ordered propagator g_{i,p(i)}. These formulas keep the
coincident midpoint terms before their flavor cancellation. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.WallHiggs
def wordWick {k:ℕ}(g:Fin k→Fin k→ℝ)(a b:Fin k→Fin 2):ℝ:=
  ∑ p:Equiv.Perm (Fin k),∏ i:Fin k,if b i=a (p i) then g i (p i) else 0

theorem permsTwo:(Finset.univ:Finset (Equiv.Perm (Fin 2))) = {1,Equiv.swap 0 1}:=by decide

def cycle3 : Equiv.Perm (Fin 3):=Equiv.swap 0 1*Equiv.swap 1 2
def anticycle3 : Equiv.Perm (Fin 3):=Equiv.swap 1 2*Equiv.swap 0 1
theorem permsThree:(Finset.univ:Finset (Equiv.Perm (Fin 3))) =
    {1,Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2,cycle3,anticycle3}:=by decide

def J3J3(g:Fin 2→Fin 2→ℝ):ℝ:=
  (wordWick g ![0,0] ![0,0]+wordWick g ![1,1] ![1,1]-
    wordWick g ![0,1] ![0,1]-wordWick g ![1,0] ![1,0])/4
def JPJM(g:Fin 2→Fin 2→ℝ):ℝ:=wordWick g ![0,1] ![1,0]
def JMJP(g:Fin 2→Fin 2→ℝ):ℝ:=wordWick g ![1,0] ![0,1]

theorem diagPair(g:Fin 2→Fin 2→ℝ):J3J3 g=g 0 1*g 1 0/2:=by
  unfold J3J3 wordWick
  rw [permsTwo]
  simp (disch:=decide) [Finset.sum_insert,Fin.prod_univ_succ,Equiv.swap_apply_def]
  ring

theorem rootPair(g:Fin 2→Fin 2→ℝ):JPJM g=g 0 1*g 1 0 ∧ JMJP g=g 0 1*g 1 0:=by
  unfold JPJM JMJP wordWick
  rw [permsTwo]
  simp (disch:=decide) [Finset.sum_insert,Fin.prod_univ_succ,Equiv.swap_apply_def]

def J3JPJM(g:Fin 3→Fin 3→ℝ):ℝ:=
  (wordWick g ![0,0,1] ![0,1,0]-wordWick g ![1,0,1] ![1,1,0])/2
def J3JMJP(g:Fin 3→Fin 3→ℝ):ℝ:=
  (wordWick g ![0,1,0] ![0,0,1]-wordWick g ![1,1,0] ![1,0,1])/2

theorem rootTriple(g:Fin 3→Fin 3→ℝ):
    J3JPJM g=(g 0 1*g 1 2*g 2 0-g 0 2*g 2 1*g 1 0)/2 ∧
    J3JMJP g=(g 0 2*g 2 1*g 1 0-g 0 1*g 1 2*g 2 0)/2:=by
  unfold J3JPJM J3JMJP wordWick
  simp only [permsThree]
  simp (disch:=decide) [Finset.sum_insert,Fin.prod_univ_succ,cycle3,anticycle3,
    Equiv.Perm.mul_apply,Equiv.swap_apply_def]
  constructor <;> ring

def prop{k:ℕ}(ℓ σ:ℝ)(φ:Fin k→ℝ)(i j:Fin k):ℝ:=green ℓ σ (φ i-φ j)
theorem diag_measured_point{ℓ:ℝ}(L:0<ℓ)(σ:ℝ){δ:ℝ}(D:δ≠0):
    J3J3 (prop ℓ σ ![δ,0])=-(h σ)^2/(2*ℓ^2):=by
  rw [diagPair]
  simp only [prop,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,sub_zero,zero_sub]
  rw [ordered_pair L σ D]
  ring

theorem root_measured_point{ℓ:ℝ}(L:0<ℓ)(σ:ℝ){δ:ℝ}(D:δ≠0):
    JPJM (prop ℓ σ ![δ,0])=-(h σ)^2/ℓ^2 ∧
    JMJP (prop ℓ σ ![δ,0])=-(h σ)^2/ℓ^2:=by
  have H:=rootPair (prop ℓ σ ![δ,0])
  rw [H.1,H.2]
  simp only [prop,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,sub_zero,zero_sub]
  rw [ordered_pair L σ D]
  exact ⟨rfl,rfl⟩

#print axioms rootTriple
#print axioms diag_measured_point
#print axioms root_measured_point
end AdS5CFT4.Localization.WallHiggs
