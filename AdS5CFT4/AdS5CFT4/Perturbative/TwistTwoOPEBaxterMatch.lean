import AdS5CFT4.Perturbative.TwistTwoOPEPhysicalRows
import AdS5CFT4.Perturbative.QSCHahnReadout
/-! Actual source log matching extracts the one-loop anomalous
half-twist shift uniquely for EVERY even spin. This is not a
fit to finite spin data. Compare the physical γ from this
independent correlator coefficient inversion with the already
verified length-two Baxter/QSC dispersion. Coupling convention
a=λ/(8π²)=2g² in the charged source; γ=2a δh. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwoOPE
open Finset AdS5CFT4.Protected.HighSpin.FiniteOPE

def genericLogRow (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ r∈range (m+1),if 2 * r ≤ m then
    treeA (2*r)*f r*block (2*r+1) (m-2*r) else 0

theorem logRow_actual (m : ℕ) :
    genericLogRow (fun r=>2*harmonic1 (2*r)) m=logRow m:=rfl

theorem actual_diagonal (f : ℕ → ℝ) (m : ℕ) :
    genericLogRow f (2*m)=
      (∑ r∈range m,treeA (2*r)*f r*block (2*r+1) (2*m-2*r))+
      treeA (2*m)*f m:=by
  have H:genericLogRow f (2*m)=
      ∑ r∈range (m+1),treeA (2*r)*f r*block (2*r+1) (2*m-2*r):=by
    unfold genericLogRow
    symm
    calc
      _=∑ r∈range (m+1),if 2 * r ≤ 2*m then
        treeA (2*r)*f r*block (2*r+1) (2*m-2*r) else 0:=by
        apply sum_congr rfl
        intro r hr
        rw [if_pos (by have :=mem_range.mp hr;omega)]
      _=_:=by
        apply sum_subset (range_subset_range.mpr (by omega))
        intro r hr hn
        simp only [mem_range] at hr hn
        rw [if_neg (by omega)]
  rw [H,sum_range_succ,Nat.sub_self]
  simp [AdS5CFT4.SUSY.PositiveBlock.coeff]

theorem log_row_unique (f g : ℕ → ℝ)
    (h : ∀ m,genericLogRow f (2*m)=genericLogRow g (2*m)) :
    f=g:=by
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih=>
    have E:=h m
    rw [actual_diagonal,actual_diagonal] at E
    have F :
        (∑ r∈range m,treeA (2*r)*f r*block (2*r+1) (2*m-2*r))=
          ∑ r∈range m,treeA (2*r)*g r*block (2*r+1) (2*m-2*r):=by
      apply sum_congr rfl;intro r hr;rw [ih r (mem_range.mp hr)]
    rw [F,add_left_cancel_iff] at E
    apply mul_left_cancel₀ _ E
    have H : 0 < ((2*(2*m)).choose (2*m):ℝ):=by
      exact_mod_cast Nat.choose_pos (show 2*m≤2*(2*m) by omega)
    unfold treeA
    positivity

theorem spectrum_from_source (f : ℕ → ℝ)
    (h : ∀ m,genericLogRow f (2*m)=measuredLog (2*m)) :
    ∀ r,f r=2*(_root_.harmonic (2*r):ℝ):=by
  have E:=log_row_unique f (fun r=>2*harmonic1 (2*r)) (by
    intro m
    rw [h m,logRow_actual,actual_source_all_coefficients])
  intro r
  rw [congrFun E r,harmonic_real]

open QSC.Hahn Complex in
theorem actual_OPE_Baxter (f : ℕ → ℝ)
    (h : ∀ m,genericLogRow f (2*m)=measuredLog (2*m)) (r:ℕ)(g:ℂ):
    2*(2*g^2)*(f r:ℂ)=
      2*I*g^2*(qPrime (2*r) (I/2)/q (2*r) (I/2)-
        qPrime (2*r) (-I/2)/q (2*r) (-I/2)):=by
  rw [spectrum_from_source f h r,exact_gamma]
  push_cast
  ring

end AdS5CFT4.Perturbative.TwistTwoOPE
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.spectrum_from_source
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.actual_OPE_Baxter
