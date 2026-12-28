import AdS5CFT4.SUSY.GluonCollinearMeasured
/-! Genuine measured one-loop F_{11} collinear occupation
matrix for total derivative n=0,1,2. All entries are checked
against the actual 2^(2n+4) source oscillator assignments.
Physical divided jets have n! normalization (F base common).
For n=2 the matrix is not symmetric in these unnormalized
coordinates, a necessary physical Gram distinction. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.GluonCollinear
open AdS5CFT4.Perturbative.HarmonicCut
set_option backward.isDefEq.respectTransparency false
def dividedState(n j:ℕ):Graded:=
 (1/((j.factorial:ℂ)*((n-j).factorial:ℂ))) • rawState n j
theorem actual_divided_action(k l:ℕ):
 (1/((k.factorial:ℂ)*(l.factorial:ℂ))) • action (gWord k l)=
 ∑j:Fin (k+l+1),(dividedEntry k l j.val:ℂ) • dividedState (k+l) j.val:=by
 rw [original_read,Finset.smul_sum]
 apply Finset.sum_congr rfl;intro j _
 simp only [dividedEntry,dividedState,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,smul_smul]
 congr 1
 have A:(k.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
 have B:(l.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero l
 have C:(j.val.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j.val
 have D:((k+l-j.val).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (k+l-j.val)
 field_simp [A,B,C,D] <;> ring
def densityRat(a b c d:Fin 3):ℚ:=
 if a.val+b.val=c.val+d.val ∧ c.val+d.val≤2 then dividedEntry c.val d.val a.val else 0
def tableRat(a b c d:Fin 3):ℚ:=
 if a.val+b.val≠c.val+d.val then 0
 else if c.val+d.val=0 then 3
 else if c.val+d.val=1 then if a=c then 10/3 else -1/3
 else if c.val+d.val=2 then
    if a=c then if c=1 then 11/3 else 43/12
    else if a.val+c.val=2 ∧ c≠1 then -1/12
    else if c=1 then -1/2 else -1/3
 else 0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
theorem low_actual_table(a b c d:Fin 3):
 densityRat a b c d=tableRat a b c d:=by
 fin_cases a<;>fin_cases b<;>fin_cases c<;>fin_cases d<;>decide +kernel
def density(a b c d:Fin 3):ℂ:=densityRat a b c d
theorem density_read(a b c d:Fin 3):density a b c d=(tableRat a b c d:ℂ):=by rw [density,low_actual_table]
theorem density_spin_swap(a b c d:Fin 3):density a b c d=density b a d c:=by
 simp only [density_read]
 congr 1
 fin_cases a<;>fin_cases b<;>fin_cases c<;>fin_cases d<;>decide +kernel
#print axioms actual_divided_action
#print axioms low_actual_table
#print axioms density_spin_swap
end AdS5CFT4.SUSY.GluonCollinear
